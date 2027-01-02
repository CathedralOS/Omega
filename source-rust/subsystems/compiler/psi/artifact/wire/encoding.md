# Terminal canonical encoding and identities

[Portable product](../../../../../../wiki/spec/terminal-psi/product.md) | [Observations](../../../../../../wiki/spec/terminal-psi/observations.md)

Psi producers and readers exchange a portable binary artifact. For a given
format and vocabulary, they must agree on the canonical bytes of a semantic
module and on which encodings are well formed. During development the format
can change. The current reader checks both markers and rejects an unsupported
one before interpreting the module body. To exchange a program across such a
change, produce it again with a writer using the reader's format and vocabulary.

The [wire codec](README.md) and these tables change together
([changes to Psi](../../README.md#changes-to-psi)). This page documents the
current layout but does not yet specify every byte needed to write an independent
decoder. The [portable product](../../../../../../wiki/spec/terminal-psi/product.md)
defines program meaning. A reader that decodes a well-formed module must still
check its obligations and obtain the authority required for execution.

The [documentation index](../../../../../../wiki/README.md) lists operation subjects.
[Proof values](../../../../../../wiki/spec/terminal-psi/mathematical_values.md) and [proof evidence rules](../../../../../../wiki/spec/terminal-psi/integer_proof_evidence.md)
define semantics; the tables below give the physical layout of every operation,
terminator, scalar-term, and proposition form the codec accepts, plus the
catalog, scalar-block-invariant, and machine rows.

## Canonical form

Semantic bytes begin with `PSITERM\0`. Inside each table, rows use fixed-width little-endian counts,
stable nonzero identities, full-width integer payloads, and explicit closed-sum
tags. Unordered sets are strictly sorted by stable identity or canonical bytes
and reject duplicates; symmetric terms use the same ordering. Parameters,
operations, jump arguments, and other execution-significant sequences retain
their declared order. Recursive terms are encoded as flat tables whose entries
refer only to earlier entries, so nesting depth is unbounded: only the encoded
size and count limits stated for each section bound a term.

### Flat tables in format 346

The physical machine contract starts with its contract ID and one declaration
tag. Tag 0 means absent. Tag 2 reuses the complete checked declaration at the
same zero-based position in the leading consecutive callable rows of the
proof scope in `DECLARATIONS`. The first non-callable ends that prefix;
positions never reset at a page, batch, or wave. Tag 1 carries a complete
inline declaration only if that slot is unavailable or differs in any field,
including the contract commitment. Reject tag 2 without a corresponding row,
an inline duplicate, and every other tag. The scope still owns the original
record. Neither the proof table nor the proof ledger is needed to expand it.
Interleaved digest records and standalone contracts retain their ordinary
optional declaration (0/1), independent of sharing.

Repeated structural rows and proof terms occupy most of a large artifact.
Format 346 stores six independent tables after the magic and little-endian
`u16` format and vocabulary markers. It elides successive operation and
scalar-result IDs. Six-byte width directories cover 24 semantic ID families
across all physically present typed ID fields
in `MACHINES`, `BLOCKS`, and `OPERATIONS`, while retaining `ScalarType` tag `6`
(`UnsizedBoolean`) so bare `bool` retains its unsized computational identity
distinct from every explicitly sized `bool<N>` through publication, alongside
format 342's shared identity prefixes, format 336's omission of absent block
parameter lists, and format 334's portable `ByteContents` Identity carrier
(tag 4) and operand (tag 9). Scalar tag 40 carries the same content place
version as scalar fields. Its selectors are separate terms, each with its own
observations. It shares repeated byte sequences within each page, including
repeated parts of otherwise distinct records. Marker 344 and older payloads
must be regenerated. Rust and Omega both use the flat layout and the same
scalar tags.

1. Identities start with two `u32` counts: identities including the implicit
   absent row zero, then packages. Live rows preserve identity-index order.
   The last `32 * packages` bytes are the strictly increasing raw package
   keys (lexicographic byte order). Each must be used. Handles are zero-based
   indices into this artifact's arena, not global package identities.

   A live row starts with a `u32`: bits 0–20 give the stored suffix length
   in bytes, bits 21–29 give the shared prefix length, and bits 30–31
   select its form. Form 0 uses the whole identity as its tail. Forms
   1, 2 and 3 insert a `u32` package handle before the tail. They denote,
   respectively, `nominal(package-owner(32:HEX),path(`, that prefix preceded
   by `side_table::`, and that prefix preceded by `machine side_table::`.
   HEX is the key's 64 lowercase hexadecimal digits. The tail includes all
   closing delimiters and projections. These forms are mandatory when the
   prefix matches.

   Copy the longest byte prefix shared with the preceding expanded tail,
   limited to 511 bytes (first row: zero). Only the suffix follows the
   optional handle. Within that suffix every literal `(32:` followed by 64
   lowercase hex digits is represented by byte `ff` and a little-endian
   `u32` handle in the same package table. This lexical rule also covers
   escaped nested identities without interpreting their syntax. Unmatched
   bytes are literal; `ff` cannot occur in UTF-8. Prefixes may split a
   multibyte character. Check UTF-8 after exact reconstruction. Reject
   invalid references, unused or unordered keys, literal key atoms and
   shorter-than-maximal prefixes. Charge expanded bytes to the load budget.
   Expanded coordinates must be nonempty, unique and at most 1 MiB each.
   Form tags do not establish validity, provenance or permission.
2. Declarations start with the optional entry. Tag 0 omits it. Tag 1 precedes
   callable tag 1 (machine) or 2 (boundary) and a nonzero little-endian
   `u64` identity.
3. Proofs start with the theorem parameters. The
   [field list](src/codecs/module_wire/module_wire.rs) assigns the remaining
   fields to declarations and proofs. Read each table in that list's order.
4. Machines start with a `u32` count. Each machine row starts with its
   six-byte [ID width directory](#body-id-widths) governing every typed ID in
   that machine's header and contract, and carries a `u32` block count where
   its nested list used to be.
5. Blocks follow machine order. Each machine starts with its six-byte
   [ID width directory](#body-id-widths) governing every typed ID in that
   machine's `BLOCKS` and `OPERATIONS` spans. Each block then begins with a
   nonzero block ID and the shortest unsigned varint
   `(operation_count << 4) | mask`. The count
   must fit `u32`. Bits 0 through 3 mark nonempty parameter, erased scalar,
   erased proof and structural parameter lists, respectively. Write only
   marked lists, in that order, each with its usual nonzero count. Then
   write the terminator and optional assembly exit. Only the following
   two terminator payloads differ from the interleaved digest:
   - Jump (14): one successor.
   - Conditional (15): nonzero condition value ID,
     then the true and false successors in order.

   Each such successor begins with its nonzero edge and target block IDs
   in the machine’s selected widths, then a byte with bits 0 through 4 marking
   runtime arguments, erased scalar arguments, erased proof arguments,
   structural arguments and cleanup actions. Bits 5 through 7 must be zero.
   Write only indicated lists in order, each with its usual nonzero count.
   The optional assembly exit follows the complete terminator only once.
6. Operations follow block order. Neither child table repeats its parent
   keys or counts. Every table must be consumed exactly.

#### Body ID widths

Each machine owns two independent six-byte little-endian width directories:
one at the start of its `MACHINES` row (covering its header and contract),
and one at the start of its `BLOCKS` span (covering both its `BLOCKS` and
`OPERATIONS` rows, emitted even for a body without blocks). Starting at bit
zero, 24 consecutive two-bit entries encode, in order:

`Block` (0), `Edge` (2), `Value` (4), `Operation` (6), `Contract` (8),
`Crossing` (10), `Place` (12), `StructuralType` (14), `Qualification` (16),
`Obligation` (18), `Machine` (20), `StructuralField` (22),
`StructuralCase` (24), `StructuralDomain` (26), `BoundaryMachine` (28),
`Service` (30), `Claim` (32), `CallableContract` (34),
`MachineDescriptor` (36), `ScalarApplication` (38), `Proposition` (40),
`EvidenceTerm` (42), `ContentDomain` (44), and `ScalarDomain` (46).

Codes 0, 1, 2 and 3 select unsigned little-endian integers of 1, 2, 4 and 8
bytes respectively. Choose the smallest width that fits every explicit occurrence in
that family within that owner (including nested operation payloads, block
parameter lists, successor arguments, structural arguments and paths,
scalar/proof/proposition terms, terminators, assembly exits, and machine
headers/contracts); use code zero for an absent family. Zero/sentinel rules
are preserved (`ScalarQualificationSetId` and `OptionalField` permit zero;
all other semantic IDs reject zero; `OptionalId` keeps its leading presence
byte and omits the ID when absent). Readers reject a wider choice and
truncated values.

Widths reset per machine, independent of wave, page or worker boundaries.
The directory does not alter `DECLARATIONS`, `PROOFS`, `IDENTITIES`, or the
interleaved identity digest. Those tables retain their individually specified
formats.

The Rust reader exposes these six ranges through [EncodedPsiTables](src/codecs/module_wire/module_wire.rs).
It borrows inline bytes and the encoded pages from the input slice. Reading
the directory checks the header, lengths and input bounds. It grants no
execution authority. Full decoding expands compressed pages into disjoint
private mapped ranges, verifies canonical spelling, and constructs the
owned execution rows. The mapping ends before the module packs its columns.

Binding folded constants changes only the declarations table. Repack that
table in canonical field order and retain the other five encoded tables.
The semantic fingerprint covers the complete resulting image. If a validated
debug section accompanies the program, replace its header fingerprint with
the new one. File and site bytes stay unchanged because folding preserves
all debug subjects.

### Canonical table packing

Unsigned varints use shortest-form little-endian base 128. Bit 7 continues
the number. Reject overflow, truncation and redundant high zero groups.
Each table starts with its unpacked byte length as a varint. Lengths through
128 are followed directly by those bytes. Longer tables split into consecutive
1 MiB pages with only the final page allowed to be shorter. Each page has
a varint packed length and exactly that many bytes. Dictionary and interval
state reset at each page. Scheduling cannot change page order.

A token's high nibble counts literal bytes and the low nibble counts copy
bytes beyond four. A nibble of 15 adds a varint excess immediately before
that run. Literal bytes come first. When they finish the page the low nibble
is zero and no copy follows. Otherwise the copy length is followed by a
varint distance code. Codes 0–3 select the four most recent distances,
initially 1, 2, 3, 4. For larger codes, subtract three to obtain the distance. Move the chosen distance to the front.
Copies can overlap, must start in this page's preceding output, and cannot
exceed 256 bytes or cross the page end.

The [dictionary encoder](src/packed.rs) fixes the unique parse. It considers
recent distances followed by the four newest positions in each of the
four- and eight-byte prefix buckets. It prefers a recent distance to a
dictionary hit only one byte longer. For matches shorter than 32 bytes a
dictionary match at the next position longer by at least two bytes defers
the copy. The last seven positions cannot start a copy. The reader checks
the exact canonical parse and interval endpoint by repacking each page.

The [interval coder](src/packed/interval.rs) codes bytes most significant
bit first in an inclusive 32-bit interval initially spanning all values.
Each byte context has a binary prefix tree with initial zero probability
2048/4096. Split at low plus the floor of the interval difference times
that probability. Zero takes the lower part including the split. One takes
the upper part. Move the numerator toward the observed outcome by one
thirty-second of the distance rounded down. Emit matching high bytes,
shifting zeros into low and ones into high. Finish with low in big-endian order.

Literal context is the preceding unpacked byte (initially zero). Token
context is 256 plus the previous low nibble (initially zero). Use equal
probabilities for the token when the unpacked position divided by 128,
rounded down, exceeds the bytes already emitted. This bounds expansion
for long runs. A page must have at least one packed byte per 256 unpacked
bytes, rounded up. Literal and copy excess contexts start at 272 and 275.
Distance contexts start at 278 plus three times the low nibble capped at
seven. Each subsequent varint byte advances the context by one.

### Term tables

Scalar terms, integer math terms, propositions, proof terms, capacity scalars
and static bindings each encode as one term table: a `u32` entry count followed
by the entries in postorder. An entry is the node's row, its form tag and
non-recursive fields as the form's table lists them, followed by one `u32`
handle per recursive operand, in declared operand order. A handle is the
zero-based position of an earlier entry in the same table. Operands of another
term family (a scalar term inside a proposition, say) are that family's own
table inside the row, not handles.

A term table is a tree. Each entry is consumed by exactly one later entry, and a
row with `k` operand handles names exactly the `k` most recent unconsumed entries,
in order; the entries left unconsumed after the last row are the
table's roots. A single term has exactly one root; a static binding list's
roots are its bindings. Decoding rejects a handle to the current or a later
entry (`TermTableForwardReference`), any other handle (`NonCanonicalTermTable`),
and a single-term table with other than one root, so a term has exactly one
table spelling. An entry count larger than the remaining bytes rejects as
truncation before any entry is read. Encoding and decoding walk a table with an
explicit stack; nesting depth never consumes host stack.

Marker 328 extends `NominalCleanup` on `StructuralTypeDeclaration` with an
optional `cleanup_machine` and a counted list of `authorized_consumers`
(`MachineId`s), and adds `consumers` (`List<List<DomainCaller>>`) and
`auto_cleanup` (`Optional<DomainCaller>`) to `DomainAccess` for unified
`AccessPlan` consumer and automatic-cleanup authorization. Marker 329 adds
optional `operational_dependencies` (`[ContractDependency<bool, Vec<u32>>; 5]`)
to `CheckedBoundaryCallable` and `forwarded_boundary_calls` to
`ClosedReachApplication` for explicit boundary static-callback delegation.
Earlier markers reject before reading the payload.

Marker 327 gives each domain observation family its own payload. Stable
has four independent flags. External uses a single read mode and a write
flag. Only Atomic carries the twelve atomic operations.

Marker 326 gives every scalar predicate in section 36 the same record layout.
The declaration always comes first. A counted list of erased type ordinals
follows it, including a zero count for a scalar-only definition. The predicate
body carries an explicit tag. Regenerate earlier artifacts with the current writer.

Marker 325 removes the redundant suspend and block boolean flags from
`CallAcknowledgementRow` (shrinking each row from 6 bytes to 4 bytes; the
3-state `suspend_modality` and `block_modality` tags remain).

Marker 324 retires external provider binding tags 4, 5, and 6 (legacy indirect
table bindings). Only binding tags 2 (syscall) and 3 (compiler intrinsic) remain
valid; retired tags fail closed with `InvalidTag`.

Marker 323 adds CpuSupports operation 159 and proposition 30. Both encode the
same two-byte field. The first byte selects x86-64 (0) or AArch64 (1). The
second is the selected ISA's [feature tag](../../../foundation/language-core/src/catalogs/cpu_features/cpu_features.rs),
independent of source case order. For example, x86-64 Bmi2 is `00 14` and
Bmi1 is `00 15` in hexadecimal. Unknown architectures, zero tags and tags
absent from the selected catalog are invalid.

The following tags are decimal. The architecture byte remains part of the
identity in both operations and propositions.

| Architecture | Feature tags in ascending order |
| --- | --- |
| x86-64 (0) | 1 Avx, 2 Fma, 3 Sse2, 4 Sse3, 5 Ssse3, 6 Sse4_1, 7 Sse4_2, 8 Avx2, 9 Pclmulqdq, 10 Avx512f, 11 Avx512bw, 12 Avx512dq, 13 Avx512vl, 14 F16c, 15 AvxVnni, 16 AesNi, 17 ShaNi, 18 CompareExchange16Bytes, 19 Avx512Vnni, 20 Bmi2, 21 Bmi1, 22 Lzcnt, 23 Popcnt, 24 Movbe, 25 Adx, 26 Avx512Vbmi, 27 Avx512Vbmi2, 28 Avx512Bitalg |
| AArch64 (1) | 1 Neon, 2 DotProd, 3 Pmull, 4 Sha3, 5 Sve, 6 Lse, 7 Fp16, 8 Rdm, 9 Crc32, 10 Aes, 11 Sha2, 12 I8mm, 13 Cssc, 14 Dit, 15 Sb |

Marker 322 adds operation tag 158 for a bounded native slice borrow. The
ordinary reference form keeps tag 145 and its single address operand.

Marker 321 appends `termination_premises` to each machine contract, after
`membership_ensures`, in the same counted membership encoding. Each row names
a progress-profile subject the contract's termination promise depends on; it
is not an entry precondition. Earlier markers reject before reading the
payload.

Marker 320 appends the selected storage plan (`1` Fixed, `2` Split) to
`TaskRuntime` section 54 origins and a `may_suspend` boolean after `entry` in
each section 54 frame row, so retained and execution demands derive directly
from the activation description. Earlier markers reject before reading the
payload.

Marker 319 retires the legacy whole-trait dynamic dispatch wire forms: section
25 (`dynamic_dispatch`) and operation tags `109` (`SelectImplementation`) and
`110` (`CallDynamic`) are removed in favor of machine values and `some`
packages. Earlier markers reject before reading the payload.

Marker 318 appends an optional `access_policy` (same `DomainAccess` encoding as
structural domains) to each `ScalarDomainDeclaration` row in the scalar
qualification catalog so whole-subject scalar reader and writer rules are
preserved across artifact encoding and ingress validation. Earlier markers
reject before reading the payload.

Marker 317 removes the retired target-family fields from the proof scope:
`source_target` on callable headers and `authored_target`, `source_target`,
`family_interface`, and `family_members` on proof-scope machine rows. Earlier
markers reject before reading the payload.

Marker 316 adds Proposition tags 28 (`PortWritten`) and 29
(`ModelSpecificWritten`) and appends `assembly_linear_disposals` (counted
`(MachineId, PlaceId)` rows for consuming boundary-trait assembly completions)
after `packages` in the semantic module payload. Earlier markers reject before
reading the payload.

Marker 315 appends each closed reach application and capture's write-frame
dependency term (`bool` present; when present, counted `(u32 formal, Ids fields)`
fixed paths followed by counted callback binder projections: tag `0` invoked
binder `u32`, tag `1` formal projection `u32 binder, u32 callee_formal` and
target tag `0` opaque, `1` exact `(u32 formal, Ids fields)`, or `2` whole
`(u32 formal, Ids fields)`) and appends each closed reach machine binding's
optional `selected_writes` published write frame after `selected_reach`.
Earlier markers reject before reading the payload.

Marker 314 extends each closed reach application and capture operational
contract payload with per-cause crash dependencies (`Trap`, `Abort`) and a
termination divergence dependency, each encoded as a boolean dependency term,
and replaces each machine binding's single crash flags with per-cause
upper-bound and selected crash flags (`[Trap, Abort]`) plus upper-bound and
selected termination flags. Earlier markers reject before reading the payload.

Marker 313 appends a counted list of forwarded callback calls to each closed
reach application, after its direct call rows. Each forwarded call encodes its
call site (`0` operation id, `1` edge id), the specialized callee machine id,
and a counted list of `(u32 callee_binder, u32 caller_binder)` pairs strictly
ordered by callee binder position. Earlier markers reject before reading the
payload.

Marker 312 starts each section 54 row with its execution owner. Tag 1 carries
the TaskRuntime start operation, requirement identity, owner path, optional
package, scope flag and authored requirement identity. Tag 2 carries the
module-local prepare boundary ID, selected machine ID and storage plan
(1 Fixed, 2 Split). The report fingerprint and common frame, signature and
suspension information follow. A machine ID must identify the body selected
by the closed prepare application; it is not a new source of call authority.
The owned-activation classification carries Park (0), Prepare (2), StepFixed
(3), Resume (4), ParkShared (5), ParkMutable (6), OpenLease (7), LeaseGet (8),
LeaseGetMutable (9), ResumeLease (10), StepFixedProgress (11), StepSplit (12),
or StepSplitProgress (13). Tag 1 is not assigned: a saved program cannot issue a
reply permit without the checked source issuer and caller-funded slot.

Marker 311 records routed memberships on exact formal arguments in machine and
boundary preconditions. A service method identifies each roster entry as
normal result or input (with its ordered runtime formal ordinal), followed by the
projection and canonical domain identity. The phases are committed separately.
For each explicitly exported provider member, the receiver compares these
rows with the checked boundary of the same requirement. Moving a premise to a
different input changes the public contract even when both inputs have the same type.

Marker 310 adds an optional requirement identity after the callable contract's
identity. Structural contracts omit it. A descriptor for a nominal contract
must retain its binding to that exact requirement.

Marker 309 appends section 55 for per-value package evidence. Earlier saved
programs must be rebuilt.

Marker 308 records which callable field of a parameter may run. The callable
envelope and service schema invocation lists use tag 1 for a whole parameter
and tag 2 for a service. Tag 3 carries the zero-based parameter position
(`u32`) and a counted nonempty path: 1 field identity (text), 2 fixed index
(`u64`), 3 case identity (text), 4 referent, or 5 element (any element of a
collection view or fixed array). The path must end at a callable.

Marker 307 adds the terminal alignment observation to scalar-read paths. Readers
check the marker before decoding the module. Rebuild earlier artifacts for this
format.

Marker 306 adds typed native address borrows (operation 145), mutability
upgrades (146), and upgraded parameter origins (reference source tag 3).
The reader rejects earlier markers before reading the payload.

Marker 305 adds the supplier's counted provider exports after its provider
selections. Each export names its schema declaration and application, its
provider declaration and identity, and the checked boundary/machine pair for
each operation. An internal provider selection does not add an export.

Marker 304 appends an optional assembly exit constraint immediately after each
block terminator. Tag 1 carries a successor block ID followed by a counted list
of register-view bytes. The successor is the jump target or the conditional's
not-taken target. Each register holds the ordinary scalar edge argument at the
same position and supplies the corresponding successor parameter. Tag 2 carries
one register-view byte for the ordinary scalar return value. Tag 3
(`HardwareEntryExit`) carries one hardware arrival-frame tag byte (`1`
`IdtNoErrorCode` 5-qword IDT frame at `[RSP]`, `2` `IdtErrorCode` 6-qword IDT
frame at `[RSP]`, `3` `Syscall` `RCX`/`R11`/`RSP` arrival with user `GS.base`)
on a `PrivilegeExit` block of an x86-64 exact-control hardware-entry
`asm machine`.

Bits 0–6 of a register byte select the physical parent. Slots 0–13 select
`rax`, `rbx`, `rcx`, `rdx`, `rsi`, `rdi`, then `r8` through `r15`. Slots
22–50 select `x0` through `x28`. Other slots reject. Bit 7 selects the
64-bit view when set and the 32-bit view otherwise. Narrow writes clear
the upper half. The live integer must match the view width and the machine
must require that architecture. Each parent occurs at most once on an
edge, even across widths. Readers reject earlier
format markers before reading the payload.

Marker 303 encodes section 54 as a counted list of task activation demands.
Structural arguments, outcomes and frame residents refer to the module's
structural storage declarations by ID. The module's target layout applications
supply their representation on the selected target. Saved programs with an
earlier marker must be rebuilt.

Marker 302 adds each theorem application's counted sum arguments after its
fixed scalar subjects: for each of the applied contract's sum subjects, in
order, the place id of the applying machine's sum formal it reads. Readers
reject earlier markers before reading the payload, so a saved program from
marker 301 or earlier must be rebuilt.

Marker 301 adds each theorem hypothesis's counted sum subjects after its
scalar formal declarations. A sum subject is one value of its sum's inductive
declaration, not its case Booleans and payload scalars. Readers reject earlier
markers before reading the payload, so a saved program from marker 300 or
earlier must be rebuilt.

Marker 300 ends each theorem contract with its counted proof parameters, as in
`machine<Inner: NonzeroIsPositive>(n: u8)`, and each theorem application with
the counted proofs it gives them, as in `Step::<inner>(n)`. Readers reject
earlier markers before reading the payload, so a saved program from marker 299
or earlier must be rebuilt.

Marker 299 ends each [theorem supply](#logical-theorem-parameters) with its
counted instantiation: one proof for each of the cited theorem's own proof
formals, as in `lifted::<inner>`. Readers reject earlier markers before
reading the payload, so a saved program from marker 298 or earlier must be
rebuilt.

Marker 297 adds the packed integer operations. Each row carries a structural
result and one or two shared structural arguments. The operation determines
the element type and extent of each input and the result. Readers check the
operation selector, immediate bounds, access, and array shape before execution.
[Fixed-width SIMD values](../../../../../../wiki/spec/language/simd.md)

Marker 296 states FloatMeaning equality as the general Identity row,
[proposition](#propositions) tag 23 at the FloatMeaning carrier, and retires
tag 19, the separate float-meaning row. The rows and their receiving checks
are unchanged; each is now one Identity value. Readers reject earlier markers
before reading the payload, so a saved program from marker 295 or earlier
must be rebuilt.

Marker 295 retires [proposition](#propositions) tag 12, byte-sequence
equality. Its one producer had no caller, so no compiled program stated it; an
Identity of two byte views' contents needs its own Identity carrier, which no
program asks for yet. Readers reject earlier markers before reading the
payload, so a saved program from marker 294 or earlier must be rebuilt.

Marker 294 publishes `Identity` between inputs and scalar terms
as [proposition](#propositions) tag 23, the general Identity row, and retires
tag 18, the structural identity row it replaces: nothing wrote tag 18, and an
Identity of two inputs at their data type is a tag 23 row. Readers reject
earlier markers before reading the payload, so a saved program from marker 293
or earlier must be rebuilt.

Marker 293 lets a theorem application name the implication it applies
by its proof source: an erased proof formal of the owner, as before, or a named
machine that does no work, whose contract is the implication. A citation of
such a machine is then a fact-only invocation that emits no call. Readers reject
earlier markers before reading the payload.

Marker 292 retains logical theorem parameters, their applications and
explicit proof supplies. An erased proof formal starts with a source-kind tag
(1 for an ordinary value parameter, 2 for a generic parameter), followed by
its source position and mathematical type identity. Calling-application operand
tag 6 identifies a proof supply separately from executable machine selection.
The shared vocabulary marker is 143. Readers reject earlier markers before
reading the payload.

Marker 291 removes the four policy bytes from suspension plans and live values,
and removes conditional carry rows (including their count) from generic
operational contracts. Readers reject earlier markers before reading the payload.

Marker 290 retires external hosted byte-read tag `3`. A reader supplied
through the current standard library returns a recoverable error. A saved
program from marker 289 or earlier must be rebuilt.

Marker 289 distinguishes callable parameter positions from named services
in provider invocation contracts. Earlier markers cannot represent that distinction.
The archived compiler-private `OMGNTI41` format recorded the same distinction in
native derivation inputs. The public saved-program path decodes the canonical Psi
publication and receives provider permissions from the executing host.

Marker 255 introduced term tables. Marker 288 retained promised normal-result domain facts separately from
declared result types. It records the owning machine before each callback
registrar and interrupt installation operation.
Operation identities remain local to that machine; earlier payloads do not
supply this coordinate and reject at the header. It also retains each structural
type's declared multiplicity: unrestricted values may be copied, affine values
may be discarded, and linear values must be consumed. This replaces the old
copy-permission bit; an earlier payload cannot supply the missing distinction.
It combines explicit
structural qualification changes and their issuer routes with normalized
service contracts, selected provider coordinates,
entry source commitments, sealed native execution meanings, typed dynamic-family
tuple members, exact numeric intrinsic sign and width, and declared boundary
result lifetime groups. Installation-bound service rows and absent versus
explicit machine-parameter upper bounds remain distinct. The incompatible
predecessor layouts, including both schemas marked 277, reject before payload
interpretation.
It also retains the independent operational ceilings and exact call formations
introduced by marker 263. It retains the runtime callable contracts,
descriptors and synchronous-entry rows
of marker 257 and the flat term tables. Every earlier module marker rejects at
the header; decoding cannot supply its missing records.

The counted structural identity in a callable contract can include a suffixed
integer operation. Its canonical text puts `domain`, the left `type` and the
right `type` before the operand expressions, for example
`add(domain(Wrapping),type(i8),type(i8),integer(127),integer(1))`.
Older readers reject these new expressions. Existing bare expressions keep
their encoding and the enclosing wire fields retain their lengths and tags.

Content terms do not nest: a separation's members are projections, so a
separated member that is itself a separation rejects, and content terms keep
their inline encoding.

Decode rejects stale markers, unknown tags, invalid identities/values,
noncanonical order/forms, structurally invalid modules, truncation, and trailing
bytes. Successful decoding re-encodes byte-for-byte; it never normalizes an
alternative spelling. The pre-release contract has no implicit migration:
semantic changes move producer, codec, interpreter, and lowerers
together. Current golden bytes establish the current format, not historical
acceptance.

[Static machines](../../../../../../wiki/spec/language/machines.md#static-declarations-and-explicit-state)
use ordinary explicit parameter positions and identities. Structural parameters,
provider signature parameters, structural places and retained-borrow parameter
roots carry no `self` flag. Removing that byte changes the canonical format;
old encodings reject through the stale-marker rule rather than being accepted
as a compatibility dialect. Access, multiplicity, qualifications and custody
remain independently checked for every ordinary parameter.

Legacy runtime conformance selectors are not callable-package evidence.
[Machine values](../../../../../../wiki/spec/language/machine_values.md) and [some packages](../../../../../../wiki/spec/language/some_packages.md)
replace source `dyn`; static named conformances remain. `SelectImplementation`
(109), `CallDynamic` (110), and section 25 describe legacy wire forms. They do not
authorize source `dyn` and must not be silently decoded as runtime callable
and package evidence. Earlier instance-bearing tags 48, 49, 52, 53, 54 and
suspension targets 3 and 4 remain unassigned and reject.

The migration must retain exact callable contracts/applications, construction
refinement, package witnesses, subject/version openings, dependent projections,
argument/reborrow mappings and result/custody evidence. Uniform package layout
requires no global witness/target roster. Source checking produces these plans;
lowering carries them; independent verification validates them. Update the
semantic marker, producer, codec, interpreter, verifier and consumers together.
New numeric tags and their byte payloads must be specified with that
implementation, not guessed here. The [migration plan](../../../../../../wiki/drafts/designs/machine_values_some.md)
owns replacement of the legacy rows and retirement of their decoders.

Operation variants are closed and typed. Their referenced values must be
available under the operation's definition/dominance rules. Each reconstructs
its logical result and obligations; an encoded proof cannot select them.

Scalar declarations encode a qualification-set identity after their payload
type. Zero denotes the bare set and has no catalog row. The module's scalar
qualification catalog follows the entry identity as eight counted tables, in the
order below. The current format retains these tables even when every table
is empty, and retains the Id formation catalog below; older markers reject
rather than selecting an optional dialect:

| Catalog table | Row fields |
| --- | --- |
| domain definitions | domain id + semantic domain id + optional required memberships + `u32` canonical identity-table index + scalar carrier type + optional predicate + optional establishment routes |
| return qualifications | machine id + edge id + source value id + result value id + return site + domain id + counted return origins |
| normalized sets | `u64` set identity + counted domain identities |
| scalar field qualifications | field id + scalar carrier type + `u64` qualification-set identity |
| primitive scalar storage qualifications | structural type id + scalar carrier type + `u64` qualification-set identity |
| qualification-change edges | machine id + edge id + `u32` argument ordinal + source value id + destination value id |
| float entry ranges | machine id + parameter value id + minimum IEEE float value + maximum IEEE float value + `bool` maximum-inclusive flag |
| integer entry ranges | machine id + parameter value id + integer type + minimum integer value + maximum integer value |

<a id="scalar-completion-prerequisites"></a>

In both domain rows an optional field is a `bool` presence flag followed by
the field when present. Required memberships are counted semantic domain ids,
and establishment routes are counted routes from the
[domain establishment-route table](#domain-establishment-routes). An absent
list and a present empty list are different values: absent establishment
routes put no issuer restriction on the domain, while a present empty list
permits no issuer. Vacuous and proved scalar completion origins require absent
establishment routes and a present required-membership list. On the same jump,
argument ordinal and scalar value, each listed membership must be retained from
the source or independently established on that arrival. Use exact applied domain
identities. Start with retained memberships and admit additions whose prerequisites
have been accounted for and whose own origin is valid. A cycle without independent support fails
regardless of row order. The destination must carry every required
ancestor. Each predicate proof uses facts available on that incoming path before the cast.
A destination invariant, another origin row or evidence from a different arrival
cannot serve as its proof. A routed ancestor still needs its authorized provenance.

Canonical identity-table references retain
[stable index identity](../../../../../../wiki/spec/proofs/contracts.md#stable-canonical-index-identity).
Producers agree on canonical typed structure, selected operation/application,
arithmetic policy, fixed core simplifications, ordering, and encoding. No
expansion cutoff or caller-selected law set enters open-index key normalization.
Compiler-local handles and compression cannot change published identity.

[Compatibility evidence](../../../../../../wiki/spec/proofs/contracts.md#exact-matching-and-evidence-transport)
retains its exact proposition, subjects, substitution and selected law authority
separately from keys. Reuse of established judgments follows
[Psi admission](../../../../../../wiki/spec/terminal-psi/product.md#publication-and-separate-consumption): the host
authorizes the trusted producer's exact artifact. Receipt requires neither
theorem rediscovery nor proof evidence replay. Proof-discovery policy and usage
are accounting; they neither rename applications nor establish claims. Closed
values retain their own evaluation obligations.

For same-family record transport, retained compatibility also identifies the
source and destination schema applications, originating field correspondence,
original callable selections and their requirement bindings, dependent
evidence, and any mutable handback obligations. Missing or inconsistent
relationships reject at admission; retaining a successful proof-search result
alone is insufficient. This specifies retained meaning, not a new numeric wire
tag or executable transport instruction.

The migration must update identity-profile provenance and evidence serialization
together, rejecting or explicitly migrating artifacts with legacy law-sensitive
keys rather than silently reinterpreting them. No new numeric wire tags are
assigned by this documentation change. Distributivity requires no runtime
polynomial representation or executable wire operation.

Mathematical proof-term tags 5 and 6, indexed theorem roots, carrier keys and
the `PSICORE` framing remain supported canonical encodings. Their presence grants
no truth, producer trust, execution permission or provider authority. Decoding
checks their representation under shared count, byte and work limits;
it does not re-decide the encoded judgment. The
[inspection/preparation split](../../../../../../wiki/spec/build/embedding.md#loading-and-preparation)
preserves canonical and structural validation while assigning execution-only
analyses to authorized preparation. No wire-format retirement follows from this
admission policy.

An optional predicate is a presence Boolean, followed when present by its
subject value id and one canonical proposition. Its domain-local subject is
value id 1 of the declared scalar carrier; every value reference in the
proposition names that subject. A routed domain retains this predicate component,
including `Truth` for a predicate-free routed theory. Neither the predicate nor
the catalog declaration establishes membership.

A return site is a `u8` tag:

| Tag | Scalar return site | Fields after the tag |
| --- | --- | --- |
| 0 | NormalExit | none |
| 1 | Completion | `u32` successor argument ordinal |

Each return origin is a `u8` tag. Origins are nonempty and strictly increasing
in the order shown, with established origins ordered by route index:

| Tag | Scalar return origin | Fields after the tag |
| --- | --- | --- |
| 0 | Forwarded | none |
| 1 | Established | `u32` zero-based index into this domain's establishment routes |
| 2 | Vacuous | none |
| 3 | Proved | none |

A normal-exit row names an actual `Return` edge and its source, and the machine's
scalar result declaration. A completion row names an actual `Jump` edge and the
exact argument/destination-parameter pair at its ordinal; its destination is a
fresh value carrying the domain and its source does not already carry it. The
source, destination and domain have the same payload carrier. These rows retain
the checker's original normal-exit decisions and alternatives; they are not
portable predicate proof evidence records or an arbitrary successor-coercion grant.

Forwarding requires the source's existing membership. A vacuous origin belongs
only to a completion introducing a predicate-free, route-free tag. An established
origin must match the exact checked machine callable, its retained authored
template callable for a specialization, or an exact closed checked-requirement
realization. A boundary-requirement route does not authorize an ordinary body
return. Every routed scalar normal return has a row. For each normal-exit row
with a predicate, the result-substituted predicate must occur in its ordinary
result `ensures` clauses, retaining every conjunct; representation validation
checks containment rather than re-proving that predicate. Missing or detached
subjects, edges, results, issuers and predicates reject.

A proved origin belongs only to an unrestricted predicate domain at an exact
completion. The destination's scalar block invariant must retain the domain's
predicate with its formal subject replaced by that destination value. Every
actual arrival owes that invariant through the ordinary lowered proof kernel;
the origin row is not a proof evidence record or an additional premise. A routed domain
still requires an established origin independently of its predicate proof.
Primitive scalar storage rows retain the same complete scalar type for homes,
references and array elements; field rows do so at the exact declared field.

#### Domain establishment routes

Scalar and structural domains share one establishment-route space. Each route
is a `u8` tag followed by the `u32` identity-table index of the declaration that
owns the route, then one more `u32` identity-table index:

<!-- domain-establishment-route-tags -->
| Tag | Domain establishment route | Fields after the tag |
| --- | --- | --- |
| 4 | CheckedRequirement | `u32` declaration identity-table index + `u32` requirement identity-table index |
| 5 | ExactMachine | `u32` declaration identity-table index + `u32` machine callable identity-table index |
| 6 | BoundaryRequirement | `u32` declaration identity-table index + `u32` requirement identity-table index |

Definitions bind their local and semantic identities, canonical theory
identity, and scalar carrier, and are strictly ordered by domain identity.
Sets are nonempty, contain strictly ordered unique domain identities, and have
unique nonzero identities; duplicate sets reject. Return rows are strictly ordered
by `(machine, edge, domain)`. Qualification-change rows are
ordered strictly by `(machine, edge, argument ordinal)`; float entry ranges by
`(machine, parameter)`, with both bounds carrying the same IEEE format. All
these bytes participate in semantic identity. Canonical encoding does not
itself authorize membership. Verification compares the exact same-carrier sets
at the named source and destination under the
[scalar qualification rules](../../../../../../wiki/spec/terminal-psi/calls_and_outcomes.md#scalar-qualifications).
An ordinary strict addition introduces only predicate-free, route-free atoms.
Predicate or routed membership still requires a checked completion. A pure
erasure goes to a strict subset, including the bare set. For a replacement,
both set differences are nonempty. The qualification-change row identifies the
transition, and the completion rows at that same edge and argument identify each
added domain exactly once under its own origin rule. A predicate-free,
route-free addition in a replacement uses the vacuous origin. The complete
source and result sets determine which domains were removed and retained.
Rows for another argument or arrival cannot establish an added domain here.
Erasing authority or cleanup obligations requires the same evidence as pure
erasure. Missing or surplus rows reject.

### Retained scalar conditions and application scope

Scalar applications, captured integer and Boolean conditions, and their
declaration scope precede the folded constant table. These rows are requirements,
not successful proof or execution authority. A receiving target must discharge
the complete requirements before execution.

The condition section encodes counted integer-range rows, counted predicate
rows, then counted completion rows:

| Condition | Row fields |
| --- | --- |
| integer range | subject + role tag + range requirement + counted bound steps |
| predicate | subject + role tag + diagnostic description + counted graph nodes + root coordinate |
| completion | subject + scalar-application identity |

The role is one byte immediately after the subject: prerequisite (1) or
completed-result judgment (2). Other tags reject. A prerequisite must be
discharged before the call or operation it protects. Independent calculations
close before entry execution; an earlier captured operand inside the entry is
checked when it becomes available, before execution resumes. An entry with an
unresolved prerequisite cannot return a publishable result. A completed-result
judgment may use observations from independently admitted execution; it cannot
justify that execution's own prerequisites. The role is explicit and does not
follow from the observation kind or diagnostic description. A completion row
requires the named calculation to finish. It carries the application identity
and no role tag.

An integer bound recipe can also compare its two top intervals for equality
(tag 9) or strict integer order (tag 10). The result bounds the comparison's
integer indicator over every pair of operand values. It is one when every
pair satisfies the comparison, zero when no pair does, and the interval
from zero through one otherwise. Multiplying an operation's result range by
a necessary branch indicator therefore tests representability on targets where
the operation can execute. Every integer carrier contains zero.

A deployment-dependent call prerequisite applies on paths reaching its
invocation. A retained predicate can express this as an implication from a
dominating branch comparison over the selected layout. The artifact reader
reconstructs the guard from the caller's control flow and the comparison's
actual operands. A branch whose outcome depends on runtime input supplies no
deployment-only premise.

Predicate node tags are integer literal (1),
Boolean literal (2), scalar observation (3), forwarding (4), negation (5), and
binary operator (6). Binary operators are `and`, `or`, equality, inequality,
less, less-or-equal, greater, greater-or-equal (tags 1 through 8). Child and
root coordinates are zero-based positions in that row's node list, not arena
handles; every child precedes its parent. Integer payloads use the canonical
sign/magnitude encoding also used by bound steps.

Ingress checks every operand's kind and requires a Boolean root, including
operands that selective evaluation may skip. Observations denote
integers; Boolean constants and combinations retain their selected builtin
meaning. Evaluation shares the ordinary scalar-predicate evaluator and cannot
establish formation by short-circuiting. Recipe equality retains both independent
application operands; success of one application does not discharge the other.
An explicitly unscoped recipe requirement retains a module-wide subject; a
failed lookup for an authored owner never becomes module authority.

A completion row contains its condition subject and exact scalar-application
identity. An evaluation application must return normally; a layout observation
must produce its defined measurement. The application kind remains explicit:
an observation does not acquire a synthetic executable entry. The requirement
exists even when no comparison consumes the result. Retention alone, a crash,
or an absent result does not discharge it. Completion neither proves the
enclosing predicate nor excuses the application's own formation conditions.
Optimizers retain the named application and any real entry it owns.

A condition subject is tagged as module-wide (1), a `u32` proof-declaration
coordinate (2), or a scalar application (4). Tag 3 is retired: a data owner's
structural type cannot replace its declaration for formation applicability. Declaration
coordinates are one-based positions in this artifact's scope catalog; zero is
absence. They are neither executable machine IDs nor source arena coordinates.
Each declaration retains a nominal identity (tag 1), the complete checked
callable description (tag 2), an unavailable-description reason (tag 3), or
an exact boundary operator requirement (tag 4: nominal owner, overload and package).
Equal nominal names do not merge distinct graph coordinates. An unavailable
description cannot supply an exact external callable join.

Scope publication retains, in order: declaration descriptions; emitted callable
associations; obligation flags;
machine/state/binder relationships; declaration
formation dependencies; declaration and obligation-owner rosters; discovery-only
provider candidates; and operational call summaries. Each summary retains calls,
recursive static argument bindings, and cleanup dependencies. Every repeated
collection is counted; spans encode their contents, never arena generations.
Machine summaries may be absent, which differs from a present empty summary.
A call's static bindings are one [term table](#term-tables) whose roots are the
call's bindings; each row is the `u32` parameter declaration, the `u32` selected
declaration and a `u32` argument count, followed by one handle per argument
binding. Static binding nesting has no depth bound.

Each emitted callable association contains a proof-declaration coordinate and
the ordinary tagged machine/boundary callable coordinate. Both directions are
unique. Ingress checks existence and exact checked-declaration equality when
the emitted callable carries that description. A same-name overload or another
specialization cannot stand in. A descriptor-less operator must match its exact
nominal owner and canonical overload, and any retained call demand must name that
same requirement. Synthetic absence cannot satisfy this operator join. Provider
satisfaction and application admission remain separate checks.
Removing dead code removes its emitted association, not the declaration graph.

Membership consumes explicitly settled provider edges, not discovery candidates.
Product eligibility is independent of retained descriptions. Declaring a proof
owner does not root an executable body; actual evaluation entries and observed
entry results still retain their bodies. Receiving validation rejects dangling
coordinates, ambiguous state ownership, repeated static parameters, and missing
spans. These declaration-graph relationships
do not authorize executable target-body selection or target-prefixed source syntax.

Target-scoped membership selects fixed ranges and predicates by their exact
recorded owner. Address-model ranges and completion requirements additionally include the selected declaration
closure and, in the primary value scope, retained ground declarations. Generated
entry conditions apply only to demanded scalar applications. Neither a catalog
entry nor an available provider candidate is itself an execution demand.

### Scalar and structural operation rows

IEEE scalar comparison uses operation tag 65, followed by a one-byte relation
(`Equal`, `NotEqual`, `Less`, `LessOrEqual`, `Greater`, `GreaterOrEqual` as 0–5)
and the left and right value identities. Both operands have the same IEEE
format and the result is Boolean. Unknown relation tags reject. This executable
operation follows FloatSemantics, including unordered NaN comparisons and equal
signed zeros; it does not assert mathematical equality facts. Source selection
and provider realization custody remain separate from these portable semantics.

Case membership uses operation tag 66, followed by the whole source place
identity, an ordered structural path, and the exact structural case identity. Its ordinary operation result is
an unqualified Boolean. Decoding and verification reconstruct readable access,
nominal case ownership, dominance and current ownership; no payload projection
or reusable mutable-storage equation is encoded by this observation.

Record construction uses operation tag 68 followed
by a counted declaration-order field roster. Each field identity is followed by
operand tag 1 (scalar value identity and optional range obligation) or tag 2
(whole structural argument, including its exact access and path). The exact
result type, multiplicity, and producer remain in the ordinary operation result.
Retired literal tag 51 and scalar-only tag 67 reject; their payloads are not
reinterpreted as the current operand roster.

The semantic scalar-block-invariant roster precedes the machine table.

| Scalar block invariant row | Fields |
| --- | --- |
| invariant | machine id + header block id + one canonical scalar proposition + counted arrivals |
| arrival | edge id + obligation id |

Rows are strictly ordered by `(machine, header)` and arrivals strictly by edge
identity. Every actual header arrival must occur exactly once. Predicate and
roster participate in semantic identity. The block-predicate representation
replaces the former dedicated range row; old bytes are rejected rather than
reinterpreted.

Closed reach applications retain an ordered telescope and finite dependency.
A selected generic callback with emitted applications keeps its original schema
identity and commitment separate from the selected public reach contract. Each
consumer records an exact concrete callee, specialization commitment, and ordered
expected argument tuple;
the verifier rejoins them to that callee's retained closed application. Argument
tags distinguish type, const, proposition, and machine selections; machine
arguments retain selected identity and contract commitment without duplicating
the callee's dependency graph. Missing, differently typed, reordered, or changed
tuples reject even if a stale commitment is unchanged. Correspondence to the
original source projection remains a compiler responsibility. Reuse of the
producer's logical judgments requires host authorization for the exact artifact;
receiving structural and installation checks retain their own obligations.
These contract records add no executable call variant or work rule.

A const telescope argument retains its existing tag `1` and counted UTF-8
`CanonicalConstValue.atom()` string. The canonical static-value profile admits
ordered arrays, records and variants containing scalar values and exact static
callable selections. A callable atom is the literal tag `static-callable`
followed by exactly three UTF-8 pieces in order: selected declaration identity,
selected application identity, and named requirement identity. Each piece uses
canonical decimal **byte length**, `:`, then those bytes; lengths have no
leading zero except `0`. The declaration is nonempty. An empty application or
requirement piece represents absence; a present identity is nonempty. Existing
record field order remains semantic. The enclosing canonical value retains its
actual declared carrier; display text contributes no identity or authority.

This atom adds no telescope tag or envelope field and reinterprets no prior
scalar or aggregate encoding. Unknown atom tags, trailing bytes and
noncanonical framing refuse through the existing canonical-profile receiving
check. The identities commit to exact selections; their framing grants no
source visibility, executable binding, provider installation or proof premise.

An unused selected family retains its selected identity, public contract
commitment, reach row, and requirement bound without requiring an executable
application or schema join header. If the same selection has retained
applications elsewhere in the module, all occurrences retain the same schema
header. Absence of that header does not classify a selected contract as nongeneric.

## Field encodings

The [width-indexed integer contract](../../../../../../wiki/spec/language/numeric_values.md#width-indexed-integers)
requires a versioned migration of integer type/value and structural scalar
encodings: retain positive `u64` semantic widths and exact values beyond 128
bits without truncation. The legacy `u16` width and `i128`/`u128` value fields
listed below are not source-language limits or permission to narrow a program.
Producer and consumer must change the semantic format together and reject
incompatible old artifacts rather than reinterpret their bytes. Validate counts,
carrier fit and resource budgets before allocating or decoding wide payloads.
This decision assigns no numeric wire tag; exact encoding work belongs to the
same implementation outcome as wide arithmetic.

A proof over a plain computational integer retains its original `i` or `u`
type. A literal in its compact range uses the existing integer-value field.
Larger literals carry every magnitude limb in scalar term 45. Both encodings
denote exact values and require no runtime layout to verify the proof.

Row fields are read in the order given. `u8`, `u16`, `u32`, `u64`, `u128`, and
`i128` are fixed-width little-endian; `bool` is a `u8` restricted to 0 or 1.
`id` is a nonzero `u64` stable identity; `count` and `index` are `u32`.
`counted(x)` is a `count` followed by exactly that many `x` items in row
order. `string` is a `count` plus UTF-8 content bounded by the content-identity
byte limit. Any tag value absent from a closed-sum table rejects.

Scalar type tag 5 carries a little-endian `u16` Boolean width from 1 through
4096. Truth in proofs and byte-sized Booleans both use width 8. Readers
reject tag 1 and out-of-range widths. Reads test only the value
bits for nonzero. A Boolean assignment stores 0 or 1 in those bits.
The restriction on wire `bool` fields above applies to serialized flags
and literals, independently of the bytes in program storage.

| Field form | Encoding |
| --- | --- |
| optional identity | `u8`: 0 absent; 1 + `id` |
| scalar type | `u8`: 2 + integer type, 3 + IEEE float format, 4 + callable contract id, 5 + Boolean width |
| integer type | `u8` kind (1 signed, 2 unsigned, 3 address-unsigned) + `u16` bit width; 4 unbounded signed or 5 unbounded unsigned carry no width |
| integer value | `u8`: 1 + `i128`; 2 + `u128` |
| IEEE float value | `u8`: 1 + `u32` bits; 2 + `u64` bits |
| IEEE float format | `u8`: 1 binary32; 2 binary64 |
| IEEE float relation | `u8`: 0 Equal, 1 NotEqual, 2 Less, 3 LessOrEqual, 4 Greater, 5 GreaterOrEqual |
| IEEE float comparison kind | `u8` per the [comparison-kind table](#ieee-comparison-kinds); propositions only — a distinct space from the relation byte |
| structural path | counted segments, each `u8`: 1 + `u32` interned field identity; 2 + `u64` fixed index; 3 referent; 4 + `u64` start + `u64` end for a fixed byte range; 6 + value id + obligation id for a runtime index; 7 + case id; 8 + structural type id + `bool` scalar-codec presence + optional scalar type for a representation view; 10 all elements (qualification paths only); retired tag 5 rejects |
| canonical path segment | `u8`: 1 + field id; 2 + `u64` fixed index; 3 + case id; 4 referent |
| canonical structural field | root place id + counted canonical path segments |
| scalar field carrier path | counted segments, each `u8`: 1 + field id; 2 + `u64` fixed index; 3 + case id; 4 referent; declared types and readable access validate every step |
| structural access | `u8`: 1 owned, 2 shared borrow, 3 mutable borrow, 4 write-only borrow |
| structural multiplicity | `u8`: 1 unrestricted, 2 affine, 3 linear |
| structural argument | place id + structural access + structural path |
| value declaration | value id + scalar type + `u64` qualification-set identity |
| erased proof formal | `u8` source kind (1 value parameter, 2 generic parameter) + `u32` source position + `u32` type identity-table index |
| projected qualification | structural path + domain id |
| structural operation result | [Compact column encoding](#operation-rows); interleaved proof record: place id + structural type id + multiplicity + counted domain ids + counted projected qualifications + counted additional input qualifications + counted qualification establishments (domain id + `u32` route index) + counted claims (claim id + structural path) |
| structural parameter | place id + `u32` position + structural type id + multiplicity + access + counted domain ids + counted projected qualifications + counted additional input qualifications |
| scalar term list | counted scalar terms |
| proof term list | counted proof terms |
| obligation id list | counted obligation ids |
| claim transfer | claim id + `u32` argument index + structural path relative to the selected argument; Case segments retain conditional payload guards |
| completion receipt | claim id + `u32` argument index + structural path relative to the selected argument |
| crash routes | counted buckets, each `u8` cause (1 Trap, 2 Abort) + counted guards; each guard `u8`: 0 truth, 1 + proposition |
| successor edge | edge id + target block id + counted value ids + scalar term list + proof term list + counted structural arguments + counted affine cleanup actions |
| residual discard | place id + structural path + structural type id |
| affine cleanup action | `u8`: 1 + place id; 2 + residual discard; 4 + place id; 6 + structural argument + structural type id + machine id + counted claim transfers + obligation id list; retired tags 3 and 5 reject |
| evidence interface | trait string + counted argument strings + counted requirements (declaring-trait string + counted argument strings + requirement string) |

Additional input qualifications distinguish facts supplied for a call from
requirements owed by the original storage, following
[lender-domain restoration](../../../../../../wiki/spec/language/dependent_values.md#mutable-receivers-and-declared-field-domains).
Each row uses the projected-qualification encoding; an empty path names a
whole-value qualification. The list is strictly ordered, and every row also
appears in the value's ordinary whole or projected qualification list. It grants
no new membership evidence. Copies and saved addresses retain the distinction;
a join retains it only when every incoming path permits the fact to expire.
Declared storage requirements, intrinsic field constraints, ownership and access
policies remain independently enforced. These rows participate in canonical
bytes and identities. Marker 253 combines these lifetimes with provider
application roles, Id formations, installed interrupt registrations, target
layout inputs and separate source and destination relocation profile requirements.
Both independently extended 252 layouts and earlier layouts reject.

The closed `u8` spaces behind the scalar field forms:

<!-- scalar-type-tags -->
| Tag | Scalar type | Fields after the tag |
| --- | --- | --- |
| 2 | Integer | integer type |
| 3 | IeeeFloat | IEEE float format |
| 4 | Callable | nonzero callable contract id |
| 5 | BooleanBits | `u16` width in 1..=4096 |
| 6 | UnsizedBoolean | none |

<!-- integer-type-tags -->
| Tag | Integer type | Fields after the tag |
| --- | --- | --- |
| 1 | Signed | `u16` bit width |
| 2 | Unsigned | `u16` bit width |
| 3 | Address | `u16` bit width |
| 4 | Unbounded signed | None |
| 5 | Unbounded unsigned | None |

<!-- integer-value-tags -->
| Tag | Integer value | Fields after the tag |
| --- | --- | --- |
| 1 | Signed | `i128` |
| 2 | Unsigned | `u128` |

<!-- ieee-float-value-tags -->
| Tag | IEEE float value | Fields after the tag |
| --- | --- | --- |
| 1 | Binary32 | `u32` bits |
| 2 | Binary64 | `u64` bits |

<!-- ieee-float-relation-tags -->
| Tag | IEEE float relation |
| --- | --- |
| 0 | Equal |
| 1 | NotEqual |
| 2 | Less |
| 3 | LessOrEqual |
| 4 | Greater |
| 5 | GreaterOrEqual |

<a id="ieee-comparison-kinds"></a>
A comparison kind is the IEEE comparison a proposition asserts. `LessThan` and
`LessOrEqual` are false when either operand is NaN; their `Not` forms are the
exact negations and are therefore true on NaN.

<!-- ieee-comparison-kind-tags -->
| Tag | IEEE float comparison kind |
| --- | --- |
| 1 | Equal |
| 2 | NotEqual |
| 3 | LessThan |
| 4 | LessOrEqual |
| 5 | NotLessThan |
| 6 | NotLessOrEqual |

<!-- boolean-tags -->
| Tag | Boolean |
| --- | --- |
| 0 | False |
| 1 | True |

<!-- optional-identity-tags -->
| Tag | Optional identity | Fields after the tag |
| --- | --- | --- |
| 1 | Present | `id` |

<!-- scalar-field-carrier-path-tags -->
| Tag | Scalar field carrier segment | Fields after the tag |
| --- | --- | --- |
| 1 | Field | field id |
| 2 | FixedIndex | `u64` index |
| 3 | Case | case id |
| 4 | Referent | — |

The optional-identity byte 0 records absence and carries no fields; the
shared optional-identity reader decodes it as the absent form rather than a
table row.

Admission kinds are shared by proof-bundle admission routes and obligation
classes:

<!-- admission-kind-tags -->
| Tag | Admission kind |
| --- | --- |
| 1 | ForeignBoundaryGuarantee |
| 2 | ProviderFact |
| 3 | CheckedAssemblyClaim |

## Scalar terms

A scalar term is a [term table](#term-tables) of scalar rows. Each row is a
`u8` form tag followed by its fields; `scalar term` below is an operand handle.

<!-- scalar-term-tags -->
| Tag | Scalar term | Fields after the tag |
| --- | --- | --- |
| 1 | Value | value id + scalar type |
| 2 | Boolean | `bool` |
| 3 | Integer | integer type + integer value |
| 4 | WrappingIntegerAdd | integer type + scalar term + scalar term |
| 5 | SaturatingIntegerAdd | integer type + scalar term + scalar term |
| 6 | WrappingIntegerSubtract | integer type + scalar term + scalar term |
| 7 | SaturatingIntegerSubtract | integer type + scalar term + scalar term |
| 8 | WrappingIntegerMultiply | integer type + scalar term + scalar term |
| 9 | SaturatingIntegerMultiply | integer type + scalar term + scalar term |
| 10 | BooleanNot | scalar term |
| 11 | BooleanEqual | scalar term + scalar term |
| 12 | IntegerEqual | integer type + scalar term + scalar term |
| 13 | IntegerLessThan | integer type + scalar term + scalar term |
| 14 | IntegerLessOrEqual | integer type + scalar term + scalar term |
| 15 | IntegerBitwiseAnd | integer type + scalar term + scalar term |
| 16 | IntegerBitwiseOr | integer type + scalar term + scalar term |
| 17 | IntegerBitwiseXor | integer type + scalar term + scalar term |
| 18 | WrappingIntegerShiftLeft | value integer type + count integer type + scalar term + scalar term |
| 19 | WrappingIntegerShiftRight | value integer type + count integer type + scalar term + scalar term |
| 20 | IntegerBitwiseNot | integer type + scalar term |
| 21 | IntegerWiden | source integer type + target integer type + scalar term |
| 22 | IntegerExactCast | source integer type + target integer type + scalar term |
| 23 | ExactIntegerShiftRight | value integer type + count integer type + scalar term + scalar term |
| 24 | ExactIntegerShiftLeft | value integer type + count integer type + scalar term + scalar term |
| 25 | ExactIntegerAdd | integer type + scalar term + scalar term |
| 26 | ExactIntegerSubtract | integer type + scalar term + scalar term |
| 27 | ExactIntegerMultiply | integer type + scalar term + scalar term |
| 28 | ExactIntegerDivide | integer type + scalar term + scalar term |
| 29 | ExactIntegerRemainder | integer type + scalar term + scalar term |
| 30 | WrappingIntegerDivide | integer type + scalar term + scalar term |
| 31 | WrappingIntegerRemainder | integer type + scalar term + scalar term |
| 32 | SaturatingIntegerDivide | integer type + scalar term + scalar term |
| 33 | SaturatingIntegerRemainder | integer type + scalar term + scalar term |
| 34 | BooleanField | content place version (`1` Entry, `2` Current) + root place id + counted canonical path segments + `u16` boolean width |
| 35 | IntegerField | content place version (`1` Entry, `2` Current) + root place id + counted canonical path segments + integer type |
| 36 | ViewExtent | root place id + counted canonical path segments + integer type |
| 37 | IeeeFloatLiteral | IEEE format tag + exact format-width bits |
| 38 | IeeeFloatField | content place version (`1` Entry, `2` Current) + root place id + counted canonical path segments + IEEE format |
| 39 | ByteSequencePredicate | predicate `u8` + root place id + counted canonical path segments |
| 40 | StructuralRead | content place version + root place id + scalar type + counted scalar-read projections |
| 41 | Application | scalar application id + scalar type |
| 42 | retired | former EntryBooleanField; rejected (tag 34 carries content place version) |
| 43 | retired | former EntryIntegerField; rejected (tag 35 carries content place version) |
| 44 | retired | former EntryIeeeFloatField; rejected (tag 38 carries content place version) |
| 45 | WideInteger | unbounded integer type + negative flag + counted little-endian `u64` magnitude limbs. Reject redundant high zeros, negative unsigned values and values with a compact encoding |
| 46 | IeeeFloatBits | IEEE format + scalar term of that format; the unsigned integer as wide as the format holding its representation bits |

Field observations (`34`, `35`, and `38`) carry an explicit content place
version byte (`1` Entry, `2` Current). An `Entry` observation names an
invocation input and requests that input's entry contents; it cannot name a
local or a result. A `Current` observation of an owned input's inline fields
means the supplied value, while a borrowed input in a normal guarantee is
observed at completion. Both versions keep the same exact root, path and
carrier checks; `BooleanField` (`34`) also carries its explicit `u16` Boolean
width. Checking-identity-only `DeclarationApplication` terms use tag `47`
outside closed publication; closed-publication decoders reject tag `47`. An
entry observation supplies no ownership or permission to read unavailable
storage.

The byte-predicate tag selects exactly one primitive: `1` is `valid_utf8`, `2`
is `no_nul`, `4` is `ascii_only`, and `8` is `non_empty`. Other values reject.
An empty path observes the whole byte descriptor; a nonempty path observes its
exact byte field. The term has Boolean type and supplies no assertion that its
predicate holds.

A scalar-read projection is a tag followed by its payload: `1` selects a field
id, `2` a fixed `u64` index, `3` a case id, and `4` a dynamic index whose
scalar index term is an operand handle; the row lists one handle per tag-4
projection, in path order, after the whole path. Tag `5` is `Referent`, has no payload, and crosses one readable
first-class reference; it does not select inline storage in the carrier.
Canonical predicate paths retain their separate `Referent` segment; conversion
into a scalar read produces this explicit tag. A nested static-reference
spelling is noncanonical and rejects rather than selecting another dialect.
Tag `6` is `Extent`, has no payload, and ends the path by observing the
selected readable byte/element descriptor's current `u64` count. A scalar or
fixed-array leaf cannot supply a live descriptor extent.
Tag `7` is `Alignment`. It has no payload and ends a path at addressable storage.
It returns the live location's guaranteed alignment as a `u64`. Indirection and
the selection of the first element of a nonempty slice are explicit path steps.
The path is nonempty. Dynamic indices keep their own fixed-integer
carriers, excluding addresses; they do not become static geometry. The exact
root declaration and each selected member or element determine the leaf type.
Selector terms participate in value substitution and structural-root
substitution. A term supplies no bounds, access or truth evidence.

## Integer math terms

The proof-only unbounded integer syntax. An integer math term is a
[term table](#term-tables); `integer math term` below is an operand handle, and
an embedded scalar term (tag 7) is a scalar term table inside the row.

<!-- integer-math-term-tags -->
| Tag | Integer math term | Fields after the tag |
| --- | --- | --- |
| 1 | IntegerLiteral | `u8` negative flag + `u128` magnitude |
| 2 | MathValue | integer type + value id |
| 3 | Add | integer math term + integer math term |
| 4 | Subtract | integer math term + integer math term |
| 5 | Multiply | integer math term + integer math term |
| 6 | ShiftLeft | integer math term + integer math term |
| 7 | Embed | scalar term table |
| 8 | Quotient | integer math term + integer math term |
| 9 | Remainder | integer math term + integer math term |

## Proof terms

A proof term is a [term table](#term-tables) of rows, each a `u8` form tag
followed by its fields; `proof term` below is an operand handle written after
the row's other fields. Proof terms are
proof-only erased actuals — they carry semantic identities for the erased
proof-formal lane, not runtime values. They appear only inside a proof term
list in the semantic module, and like scalar terms their nesting has no depth
bound. A Scalar leaf embeds a scalar term table; it records one scalar field of a
record/enum carrier construction and never stands in for a runtime operand.

<!-- proof-term-tags -->
| Tag | Proof term | Fields after the tag |
| --- | --- | --- |
| 1 | Construction | type identity string + `bool` case-identity flag (+ case identity string when set) + counted field identity strings + one proof term per field |
| 2 | Formal (block scope) | `u32` position |
| 3 | Scalar | scalar term table |
| 4 | Array | type identity string + `u32` element count + one proof term per element |
| 5 | Mathematical | type identity string + counted canonical mathematical proof evidence bytes |
| 6 | MathematicalApplication | result type identity string + counted canonical mathematical-function proof evidence bytes + `u8` formal namespace (0 block, 1 invocation) + counted `u32` caller proof-formal positions |
| 7 | InvocationFormal | `u32` position in the machine contract proof roster |
| 8 | MixedMathematicalApplication | tag 6's fields, except each counted argument is a `u8` kind: 0 + `u32` caller proof-formal position; 1 + scalar source carrier identity string + scalar term table |
| 9 | Projection | type identity string + `u32` formal position + counted field identity strings |

For a by-value erased aggregate parameter, the call identifies the declared
type of the record or fixed array. The decoder checks constructor fields in
declaration order, all array elements against the declared extent and element
type, and scalar literals against their carriers. A forwarded argument names a
proof parameter of the same type in the caller's machine contract.

## Content terms and places

The conservation algebra and content-place grammar used by proposition 9.

| Field form | Encoding |
| --- | --- |
| content algebra | `u8` kind (1 IntervalSet, 2 Quantity) + parameter string |
| content structural place | `u8` version (1 entry, 2 current) + root place id + counted segments; each `u8`: 1 + field-name string, 2 + `u64` fixed index, 3 + case-name string |
| content transformation claim projection | claim id + projection domain id + `u64` projection report fingerprint + content structural place |
| content transformation derivation | content conservation (algebra + left term + right term) + counted lineage-root claim ids + counted lineage steps + counted input claim projections + counted output claim projections |
| content lineage step | producer operation id + counted input claim ids + counted output claim ids |

Transformation derivations and their input/output rosters are unordered sets,
strictly sorted by the representation's lexicographic field order; duplicates
and alternative ordering reject. Parent arguments retain positional operand
order. Neither order supplies authority. The reconstructed obligations and
execution behavior follow the [ownership contract](../../../../../../wiki/spec/terminal-psi/ownership.md).

Lineage steps retain causal order; each step's input and output claim rosters
are strictly increasing sets. Marker 183 adds these completed producer links
for local common-root reunion. A link must name an actual dominating producer
with those exact claim transfers; the serialized roster supplies no authority
by itself.

<!-- content-term-tags -->
| Tag | Content term | Fields after the tag |
| --- | --- | --- |
| 1 | Projection | domain id + `u64` projection report fingerprint + content structural place |
| 2 | Separate | counted projections (tag 1 rows); a nested separation rejects |

## Propositions

A proposition is a [term table](#term-tables) of rows, each a `u8` form tag
followed by its fields. `proposition` below is an operand handle; scalar,
integer math and content operands are their own encodings inside the row.

<!-- proposition-tags -->
| Tag | Proposition | Fields after the tag |
| --- | --- | --- |
| 1 | Truth | — |
| 2 | Falsehood | — |
| 3 | Atom | proposition id |
| 4 | Equal | scalar term + scalar term |
| 5 | LessThan | scalar term + scalar term |
| 6 | LessOrEqual | scalar term + scalar term |
| 7 | Conjunction | `u32` conjunct count + one proposition per conjunct |
| 8 | Implication | premise proposition + conclusion proposition |
| 9 | ContentConservation | content algebra + content term + content term |
| 10 | Disjunction | `u32` disjunct count + one proposition per disjunct |
| 11 | IeeeFloatComparison | IEEE float comparison kind + IEEE float format + canonical structural field + canonical structural field |
| 13 | StructuralCaseMembership | content place version + canonical structural field + case id |
| 14 | IntegerMathEqual | integer math term + integer math term |
| 15 | IntegerMathLessThan | integer math term + integer math term |
| 16 | IntegerMathLessOrEqual | integer math term + integer math term |
| 17 | ScalarIeeeFloatComparison | IEEE float comparison kind + IEEE float format + scalar term + scalar term |
| 20 | FloatIntegerConversion | scalar source + scalar integer result + projection contract + semantic application contract |
| 21 | IeeeFloatIntegerExact | scalar source + integer type |
| 22 | IntegerIeeeFloatExact | scalar integer source + IEEE target format |
| 23 | Identity | counted Identity values + `u32` left value position + `u32` right value position |
| 24 | IsMere | proposition |
| 25 | Universal | carrier structural type id + binder place id + proposition (the body, which names the bound value as the binder place) |
| 26 | Squash | proposition (the squashed one) |
| 27 | Boxed | proposition (the boxed strict one) |
| 28 | PortWritten | scalar term + scalar term (`port: u16`, `byte: u8`) |
| 29 | ModelSpecificWritten | scalar term + scalar term (`index: u32`, `value: u64`) |
| 30 | CpuSupports | architecture byte and ISA feature tag, as for operation 159 |

Tags 12, 18 and 19 are retired; a decoder rejects them.

Tag 23 is `Identity` at a type: two values of one carrier are the same
value. Its layout is a counted list of values, then the `u32` positions of the
left and right value. Each value is a carrier followed by an operand. A module
can publish an input or field at its data carrier, a typed scalar term, a
float meaning, or a selected operation applied to earlier values. An input's
canonical field path must end at its exact record, sum, mixed or fixed-array
type. Module admission checks each scalar term and resolves each selected
operation through its closed conformance. Type parameters, schema formals
and frontend declaration handles belong to the producer's checking form.
The decoder rejects their tags.

| Carrier tag | Form | Fields |
| --- | --- | --- |
| 0 | Parameter | `u32` type binder |
| 1 | Scalar | scalar type |
| 2 | Structural | structural type id |
| 3 | FloatMeaning | IEEE float format |
| 4 | ByteContents | none |

| Operand tag | Form | Fields |
| --- | --- | --- |
| 0 | Input | canonical structural field |
| 1 | Scalar | scalar term |
| 2 | Formal | `u32` formal position |
| 3 | Application | Boolean supplier flag, then when set the supplier's `u32` slot and `u32` generation; the applied declaration's `u32` slot and `u32` generation; counted `u32` positions of earlier values |
| 4 | FloatMeaning | one clause row, below |
| 5 | SelectedApplication | 32-byte selection commitment and counted `u32` positions of earlier arguments |
| 9 | ByteContents | sub-tag `0` (`Observation`: `ContentPlaceVersion` tag `1` Entry or `2` Current, `PlaceId`, counted projection steps `1` Field `StructuralFieldId`, `2` FixedIndex `u64`, `3` Case `StructuralCaseId`, `4` Index scalar term, `5` Referent) or sub-tag `1` (`Literal`: counted bytes) |

A selected application's commitment is BLAKE3 over the domain
`omega.psi.selected-clause-operation.v1\0` followed by the canonical nominal
identities of the supplying conformance, original public requirement and
selected realization in that order. Each identity has its UTF-8 byte length
as a little-endian `u64` before its bytes. The receiver resolves the selection
under the contract's owning machine. It checks the argument and result carriers
against the selected machine and requires an unconditional, pure, terminating
operation. Previous Identity encodings keep their original tags and layouts.
A reader predating tag 5 rejects an artifact that uses it.

A source application names a declaration and its arguments in order. The declaration
is a trait operation with its supplying record, a machine with a result, or a
case of a data declaration applied to its fields.

An Identity at the FloatMeaning carrier records structural meaning equality
before a call supplies its actual arguments and result. Every value of it is a
FloatMeaning value whose carrier format is its row's format, and a meaning
operand's slot is the position of an earlier value of the same Identity; slots
are not runtime values or module proof-value ids.

| Clause row tag | Form | Fields |
| --- | --- | --- |
| 0 | Projection | scalar term + [projection contract](#float-meaning-rows) |
| 1 | Application | float semantic contract identity + IEEE float format + counted clause operands |

| Clause operand tag | Form | Fields |
| --- | --- | --- |
| 0 | Format | IEEE float format |
| 1 | Meaning | `u32` earlier clause slot |
| 2 | Integer | scalar term with the catalog's exact integer carrier |

Receiving checks each exact catalog commitment, ordered application signature,
permanent format, unique topological rows and complete connection to the two
equality roots. Calls substitute all scalar sources simultaneously and bind
them to actual literals, parameters, block parameters, operations or call
results. Storage bindings resolve Entry/Current fields to their exact captured
observations first. A bodyless contract does not invent a machine owner.
This equality keeps NaN meanings reflexive and distinguishes signed zeros;
it grants neither IEEE comparison facts nor raw representation identity.

`FloatIntegerConversion` records a total graph of an authenticated integer-result
catalog row: undefined conversion makes the relation false rather than forming
a partial integer term. The artifact checker validates both scalar terms, the
float projection, the full catalog commitment and its integer result carrier.
Calls bind the source and normal-completion result independently.
`IeeeFloatIntegerExact` names only an existing source and destination carrier.
It requires a finite integral value within the exact integer bounds and
preserves the positive-zero meaning; negative zero is not silently erased.
Neither relation is a meaning-valued catalog application or raw identity.

Each input of an Identity row denotes the complete value at its path in the
enclosing predicate's invocation frame, and both endpoints have one carrier.
This encoding retains explicit typed data identity without enumerating fields
or array elements and does not encode an executable equality operation. A source `==` fact cannot populate it
without checked evidence connecting the selected comparison to identity.

The ratified [float identity rule](../../../../../../wiki/spec/terminal-psi/mathematical_values.md#float-equality-and-source-identity)
requires exact raw IEEE representation identity to remain distinct from IEEE
comparison and payload-erased meaning equality. This table does not itself add
a scalar identity encoding or validate an old artifact under new semantics.
Any vocabulary/codec extension must retain format, exact value subjects and
authenticated derivations, and update producer and receiving verifier together.

## Operation rows

A block row is a block id, counted parameter value declarations, counted erased
scalar formal declarations, counted erased proof formals, counted structural
parameters, an operation count, one terminator row, and an optional
assembly exit constraint.

An operation row contains the following fields in order.

1. One flags byte. Bits 0–1 select unit (0), scalar (1) or structural (2).
   Bits 2, 3 and 4 indicate a binding, required contract and suspension
   crossing respectively. Bit 5 marks a classified secret scalar result
   (`ScalarSecrecy::Secret`). Bits 6 and 7 omit the operation ID and scalar
   result ID respectively. Result 3 or either scalar-only bit (5, 7) on a
   non-scalar result rejects.
2. Nonzero operation ID in the selected width unless bit 6 is set.
3. Present fields in flag order. Binding is a shortest unsigned varint
   (`u32`, including zero). Contract and crossing IDs use their respective
   widths and must be nonzero.
4. The result payload selected by the low two bits.
5. Operation tag (`u8`) and the fields listed below for that tag.

Keep two previous IDs, both initially zero at each machine boundary. Every
operation updates the operation ID. Only a scalar result updates the scalar
ID; neither block parameters nor operands affect it. In either sequence the
next ID is implicit exactly when it is the mathematical successor of its
predecessor. Omit that field (the scalar ID is first in its payload) and set
the corresponding flag. Reject implicit overflow, explicit zero and explicit
successors. Only physically encoded IDs contribute to the width directory.
The logical IDs and the fixed-width contract/digest encoding are unchanged.

A structural operation result in the operations table starts with nonzero
place and structural type IDs in their respective widths, then one descriptor byte.
Bits 0–1 encode multiplicity (1 unrestricted, 2 affine, 3 linear; reject 0).
Bits 2–6 indicate nonempty lists in order: qualifications, projected
qualifications, additional input qualifications, establishments, claims.
Write only the present lists in their usual counted form. Reject explicit
empty lists. Claim IDs and paths always belong to this particular result.

Bit 7 reuses the previous nonempty projected qualification list in this
machine. Set it **and bit 3** and omit that list's bytes exactly when the
ordered path/domain pairs are identical to the remembered list. Remember
each new nonempty inline list across blocks, ignoring results without
projections. Forget it after 15 reuses or at the machine boundary. This
bounds the number of uses of one inline list to 16, independent of page
boundaries or encoder scheduling. Reject a missing predecessor, reuse
without bit 3, or an inline duplicate while reuse is available. These rules
describe the flat column only; the interleaved record used by proof digests
retains its explicit fields.

For goal-free scalar leaves, each operand value ID must resolve to a unique
scalar declaration in the machine. The operand and result types must satisfy
the operation's scalar schema. For example, integer equality accepts different
computational integer carriers and has a boolean result. Wrapping integer
addition requires both operands and the result to share an integer carrier.

<!-- operation-tags -->
| Tag | Operation | Fields after the tag |
| --- | --- | --- |
| 1 | IntegerConstant | integer value |
| 2 | BooleanConstant | `bool` |
| 3 | WrappingIntegerAdd | left value id + right value id |
| 4 | SaturatingIntegerAdd | left value id + right value id |
| 5 | WrappingIntegerSubtract | left value id + right value id |
| 6 | SaturatingIntegerSubtract | left value id + right value id |
| 7 | WrappingIntegerMultiply | left value id + right value id |
| 8 | SaturatingIntegerMultiply | left value id + right value id |
| 9 | BooleanNot | operand value id |
| 10 | BooleanEqual | left value id + right value id |
| 11 | IntegerEqual | left value id + right value id |
| 12 | IntegerLessThan | left value id + right value id |
| 13 | IntegerLessOrEqual | left value id + right value id |
| 14 | IntegerBitwiseAnd | left value id + right value id |
| 15 | IntegerBitwiseOr | left value id + right value id |
| 16 | IntegerBitwiseXor | left value id + right value id |
| 17 | WrappingIntegerShiftLeft | value id + count value id |
| 18 | WrappingIntegerShiftRight | value id + count value id |
| 19 | IntegerBitwiseNot | operand value id |
| 20 | IntegerWiden | operand value id |
| 21 | IntegerExactCast | operand value id + obligation id |
| 22 | ExactIntegerShiftRight | value id + count value id + obligation id |
| 23 | ExactIntegerShiftLeft | value id + count value id + obligation id |
| 24 | ExactIntegerAdd | left value id + right value id + obligation id |
| 25 | ExactIntegerSubtract | left value id + right value id + obligation id |
| 26 | ExactIntegerMultiply | left value id + right value id + obligation id |
| 27 | ExactIntegerDivide | left value id + right value id + obligation id |
| 28 | ExactIntegerRemainder | left value id + right value id + obligation id |
| 29 | WrappingIntegerDivide | left value id + right value id + obligation id |
| 30 | WrappingIntegerRemainder | left value id + right value id + obligation id |
| 31 | SaturatingIntegerDivide | left value id + right value id + obligation id |
| 32 | SaturatingIntegerRemainder | left value id + right value id + obligation id |
| 33 | DirectCall | `u8` [direct-call kind](#direct-call-kinds) + that kind's fields |
| 34 | retired | former CallUnit; rejected (use tag 33 kind 2) |
| 35 | BoundaryCall | boundary machine id + counted value ids + counted structural arguments + counted completion receipts + counted requirement obligation ids |
| 36 | PortWrite | service id + `u16` port + `u8` value |
| 37 | EstablishTrivialAffineLocal | place id |
| 38 | retired | former BooleanStructuralField; rejected (use tag 47 ScalarStructuralField with explicit `BooleanBits(width)` result type) |
| 39 | retired | former CallStructuralScalar; rejected (use tag 33 kind 3) |
| 40 | EstablishByteSequenceLiteral | destination place id + counted bytes + counted qualification domain ids |
| 41 | retired | former CallStructural; rejected (use tag 33 kind 4) |
| 42 | EstablishScalarCase | case id + counted fields (field id + value id + optional obligation id) |
| 43 | WriteOnlyPrimitiveStore | destination place id + structural path + value id + optional range obligation id |
| 44 | IeeeFloatConstant | IEEE float value |
| 45 | NearestIeeeFloatFusedMultiplyAdd | left value id + right value id + addend value id |
| 46 | StructuralScalarFieldStore | destination place id + structural path + field id + value id + optional range obligation id |
| 47 | ScalarStructuralField | source place id + scalar field carrier path + field id (handles both numeric and `BooleanBits(width)` scalar fields) |
| 50 | retired | former CallStructuralWithScalarArguments; rejected (use tag 33 kind 5) |
| 55 | retired | whole-place ByteSequenceLength payload is rejected |
| 56 | retired | whole-place ByteSequenceRead payload is rejected |
| 57 | retired | whole-place ByteSequenceSubslice payload is rejected |
| 58 | StructuralByteSequenceFieldStore | destination place id + structural path + field id + source place id + length value id + obligation id |
| 59 | StructuralByteSequenceFieldLength | source place id + structural path + field id |
| 60 | StructuralByteSequenceFieldByteStore | destination place id + structural path + field id + index value id + value id + length value id + obligation id |
| 61 | retired | former primitive establishment without receiving evidence |
| 117 | EstablishPrimitiveLocal | value id, optional receiving obligation id |
| 62 | PrimitiveScalarRead | source place id + structural path (empty path selects the root; nonempty path may carry `RuntimeIndex`) |
| 63 | retired | whole-place ByteSequenceWrite payload is rejected |
| 64 | EstablishScalarArray | counted value ids |
| 65 | IeeeFloatCompare | IEEE float relation + left value id + right value id |
| 66 | StructuralCaseMembership | source place id + structural path + case id |
| 68 | EstablishRecord | counted fields (field id + [record field operand](#record-field-operands)) |
| 69 | EstablishReference | structural argument + `bool` storage-view presence (when true: byte-offset value id + `u8` storage-view form: 0 whole aggregate, 1 + scalar type, 2 + exclusive byte-end value id + bounds/extent/alignment obligation id for a record reference) |
| 70 | ReleaseReference | place id + structural path (empty path selects the root) |
| 75 | retired | former range-checked StructuralScalarFieldStore; rejected (tag 46 carries optional range obligation id) |
| 77 | MoveStructuralField | source place id + structural path + field id |
| 78 | StoreStructuralField | `u8` [structural store mode](#structural-store-modes) + destination place id + structural path + field id + structural argument |
| 118 | retired | former intact discardable StoreStructuralField; rejected (use tag 78 mode 1) |
| 79 | EstablishElementView | destination place id + source structural argument + element type id + element-view region |
| 98 | EstablishMutableElementView | destination place id + source structural argument + element type id + element-view region |
| 80 | retired | rejected; old whole-place element-length payload |
| 81 | retired | former whole-element ElementViewRead rejected (use tag 160 with an empty path) |
| 82 | retired | whole-place ElementViewSubslice payload is rejected |
| 83 | EstablishStructuralCase | structural case id + counted fields (field id + [record field operand](#record-field-operands)) |
| 84 | StructuralLeafCopy | source place id + structural path |
| 85 | StructuralCaseLeafCopy | canonical structural field (source place id + canonical path whose `Case` steps name the case the authorizing edge selected) |
| 86 | StructuralByteSequenceFieldRead | source place id + structural path + field id + index value id + length value id + obligation id |
| 89 | retired | former projected PrimitiveScalarRead; rejected (tag 62 carries structural path) |
| 90 | retired | former projected WriteOnlyPrimitiveStore; rejected (tag 43 carries structural path) |
| 91 | TrappingInteger | `u8` primitive (1 add, 2 subtract, 3 multiply, 4 divide, 5 remainder, 6 shift left, 7 shift right, 8 convert; others reject) + its operand value ids: left + right, value + count, or the one conversion operand. No cause, guard, or frontier follows: the operation is its own `Trap` site |
| 92 | retired | former projected ElementViewRead rejected (use tag 160 with a path to the scalar leaf) |
| 93 | AtomicAccess | place id + structural path + `u8` event (1 load + ordering; 2 store + value id + ordering; 3 read-modify-write + `u8` operation (1 add, 2 subtract, 3 and, 4 or, 5 xor) + operand value id + ordering; 4 swap + value id + ordering; 5 compare-exchange + expected value id + replacement value id + success ordering + failure ordering, whose scalar result is the observed resident; 6 single-attempt compare-exchange + custody + the same four fields, whose result is the canonical structural outcome, including Uncommitted, with no scalar observed prior; others reject) + optional resident obligation id. Each ordering is a `u8` (1 NoOrdering, 2 Receive, 3 Publish, 4 ReceivePublish, 5 GlobalOrder; others reject). Ordering legality, the static carrier path, field type, and root authority are verification's judgments |
| 94 | EstablishZeroedStructural | none; the result declaration names the whole type whose every runtime leaf begins zero (recursively all-scalar-leaf records and their fixed arrays) |
| 95 | EstablishByteSequenceConcatenation | left byte-sequence operand + right byte-sequence operand + capacity obligation id (the sum of the two observed lengths fits the result declaration) |
| 96 | ByteSequenceStore | destination place id + source place id + length value id + obligation id; replaces the complete live value through a borrowed bounded owner |
| 97 | ElementViewWrite | destination structural argument + structural element path + index value id + value id + length value id + obligation id (index < length) |
| 99 | FloatResultPolicy | `u8` policy (1 Trapping + raw result value id; 4 Saturating + raw result value id + eligible value id; others reject) |
| 100 | StructuralByteViewFieldStore | destination place id + structural path + field id (zero: the whole destination) + source place id + optional predicate obligation id |
| 101 | ScalarRepresentationView | operand value id + optional landing obligation id (absent for total bit re-view; present for integer-to-`bool` landing) |
| 102 | retired | former validated ScalarRepresentationView; rejected (tag 101 carries optional landing obligation id) |
| 103 | EstablishStructuralLocal | none; the result declaration supplies the structural local's home |
| 104 | ByteSequencePredicate | byte-sequence operand + `u8` predicate (1 ValidUtf8, 2 NoNul, 4 AsciiOnly, 8 NonEmpty; others reject) |
| 105 | ByteSequenceEqual | left byte-sequence operand + right byte-sequence operand |
| 106 | retired | former predicate-checked StructuralByteViewFieldStore; rejected (tag 100 carries optional predicate obligation id) |
| 107 | EstablishStructuralArray | counted structural arguments, the ordered owned elements |
| 108 | retired | former projected ReleaseReference; rejected (tag 70 carries structural path) |
| 111 | retired | former EstablishReference with storage view; rejected (tag 69 carries storage-view presence flag) |
| 112 | ElementViewLength | source place id + structural access + structural path |
| 113 | ByteSequenceSubslice | source place id + structural access + structural path + start value id + end value id + length value id + obligation id |
| 114 | ElementViewSubslice | source place id + structural access + structural path + start value id + end value id + length value id + obligation id |
| 115 | ByteSequenceLength | source place id + structural access + structural path |
| 116 | retired | former restricted WriteOnlyPrimitiveStore; rejected (tag 43 carries optional range obligation id) |
| 119 | AtomicFence | `u8` ordering (1 Receive, 2 Publish, 3 ReceivePublish; others reject) |
| 120 | EstablishAccessReference | structural argument + `u8` resident flag (1 + base field id + length field id + granted domain id + resident domain id; 0 interprets the source's own declared RAM) |
| 121 | RegisterAccess | optional service id + `u16` catalog identity + declared scalar input IDs (plus byte-sequence place id for `0x507`/`0x508` prefetch or target machine id for `0x302` `ModelSpecificEntryWrite`); presence of `service` must match the catalog operation's service-authority requirement |
| 122 | EstablishNativeCodeLayout | machine id |
| 123 | StorageAddress | structural argument |
| 124 | MoveStructuralValue | structural argument (owned source) |
| 125 | TransformContent | counted structural arguments containing exactly one raw payload + counted parent structural arguments + counted content transformation derivations |
| 126 | retired | former authority-free RegisterObservation; rejected (use tag 121 RegisterAccess with absent optional service id) |
| 127 | EstablishActivationClaim | `u64` bound + committed value id + backing type id + established case id + rejected case id |
| 128 | ReleaseActivationClaim | structural argument + claim id |
| 129 | SplitActivationClaim | structural argument + claim id + `u64` static cut + runtime cut value id + covered case id + rejected case id |
| 130 | MergeActivationClaim | lower structural argument + upper structural argument + lower claim id + upper claim id + covered case id + rejected case id |
| 131 | retired | former restricted-resident AtomicAccess; rejected (tag 93 carries optional resident obligation id) |
| 132 | ReadScalarApplication | scalar application id |
| 133 | GlobalDescriptorTable | service id + `u8` operation (0 Store, 1 Load) + structural argument |
| 134 | ActivateTaskRegister | service id + `u16` descriptor-table entry count + descriptor-table structural argument + task-state structural argument + selector value id + scratch structural argument |
| 135 | ReadTaskRegister | service id |
| 136 | ReloadSegmentDescriptors | service id + `u16` descriptor-table entry count + `u8` reload (0 Code, 1 Data) + descriptor-table structural argument + selector value id + scratch structural argument |
| 137 | ReadSegmentSelector | service id + `u8` segment register (0 Code, 1 Data, 2 Extra, 3 Stack, 4 Fs, 5 Gs) |
| 138 | SelectMachine | descriptor id; the scalar result has the descriptor's callable contract type |
| 139 | CallMachine | callee value id + callable contract id + counted scalar argument value ids + erased scalar terms + erased proof terms + structural arguments + claim transfers + requirement obligation ids + crash continuations |
| 140 | DecomposeStructuralValue | structural argument naming the owned subject; unit result |
| 141 | StorageAlignment | shared structural argument naming the observed location |
| 142 | PackedIntegerBinary | selector byte, optional immediate or shuffle indices, left and right structural arguments. Selector 209 is one carryless product on two 16-byte arrays. Its immediate is 0 through 3. Bits 0 and 1 select the left and right little-endian 64-bit halves respectively. The result is 16 little-endian bytes. Selector 11 retains its two-product XOR. Selectors 210–213 are AES encrypt, encrypt last, decrypt and decrypt last with key addition last. Selectors 214–215 are AES encrypt and decrypt with key addition first. Selectors 216–217 perform SHA256MSG1 (also SHA256SU0) and SHA256MSG2. Selector 218 is RAX1. These have no immediate. |
| 143 | PackedIntegerUnary | selector byte, optional shift count, source structural argument. Selectors 88–89 are AES mix columns and inverse mix columns without a shift count. |
| 144 | ElementViewFixedArray | source structural argument naming a shared element or byte view + length value id + `u64` extent + obligation id; affine shared reference to `[T; extent]` result, immediately after the view's length measurement |
| 145 | BorrowAt | address value id + optional element count value id (absent for single reference, present for bounded slice) |
| 146 | UpgradeMutability | structural argument selecting the input shared reference or typed view; the affine mutable result preserves its referent or exact view geometry, extent and lifetime |
| 147 | FixedArrayLength | shared structural argument naming the fixed array |
| 148 | PackedFloatBinary | selector byte (0 AddF32x4, 1 SubF32x4, 2 MulF32x4, 4 AddF32x8, 5 SubF32x8, 6 MulF32x8, 8 DivF32x4, 9 AddF64x2, 10 SubF64x2, 11 MulF64x2, 12 DivF64x2, 13 CmpEqF32x4, 14 CmpLtF32x4, 15 CmpLeF32x4, 16 CmpEqF64x2, 17 CmpLtF64x2, 18 CmpLeF64x2, 19 MinF32x4, 20 MaxF32x4, 21 MinF64x2, 22 MaxF64x2, 23 MinF32x8, 24 MaxF32x8, 25 AddF32x16, 26 MulF32x16, 27 ConcatPairF32x4ToF32x8, 28 CmpEqF32x8, 29 CmpLtF32x8, 30 CmpLeF32x8; 3 and 7 retired), left and right structural arguments |
| 149 | PackedFloatTernary | selector byte (0 FmaF32x4, 3 FmaF32x8, 5 FmaF64x2, 6 BitSelectF32x4, 7 FmaF32x16, 8 BitSelectF32x8; 1, 2, and 4 retired), a, b, and c structural arguments |
| 150 | MachineAddress | machine id |
| 151 | ByteSequenceRead | source place id + structural access + structural path + index value id + length value id + obligation id |
| 152 | ByteSequenceWrite | destination place id + structural access + structural path + index value id + value id + length value id + obligation id |
| 153 | PackedFloatUnary | selector byte (0 SplatF32x8, 1 HsumF32x8, 2 SqrtF32x4, 3 SqrtF64x2, 4 ConvertI32x4ToF32x4, 5 ConvertF32x4ToI32x4Saturating, 6 NegF32x4, 7 ShuffleF32x4 + `u8` control mask, 8 AbsF32x4, 9 AbsF64x2, 10 NegF64x2, 11 HsumF32x4, 12 HminF32x4, 13 HmaxF32x4, 14 HsumF64x2, 15 HminF64x2, 16 HmaxF64x2, 17 LoadLeF32x4, 18 StoreLeF32x4, 19 LoadLeF64x2, 20 StoreLeF64x2, 21 ConvertF16x4ToF32x4, 22 ConvertF32x4ToF16x4, 23 ConvertF16x8ToF32x8, 24 ConvertF32x8ToF16x8, 25 ConvertF32x8ToI32x8Saturating, 26 ConvertI32x8ToF32x8, 27 LowHalfF32x8, 28 HighHalfF32x8, 29 NegF32x8), source structural argument |
| 154 | FxState | `u8` operation (0 Save, 1 Restore) + structural argument |
| 155 | IntegerBitOp | `u8` operation (0 TrailingZeros, 1 LeadingZeros, 2 SwapBytes, 3 CountOnes) + operand value id |
| 156 | PackedIntegerTernary | selector byte (0 TableLookup2U8x16, 1 MulAddI16x8, 2 MulSubI16x8, 3 WidenMulAddU8x8ToU16x8, 4 UdotAddU8x16ToU32x4, 5 SdotAddI8x16ToI32x4, 6 UsdotAddU8I8x16ToI32x4, 7 SdotAddI8x32ToI32x8, 8 UsdotAddU8I8x32ToI32x8, 9 UsdotAddU8I8x64ToI32x16, 10 SHA256RNDS2, 11 SHA256H, 12 SHA256H2, 13 SHA256SU1, 14 EOR3, 15 BCAX), a, b, and c structural arguments. Destructive forms read the old destination as a. SHA256RNDS2 supplies its implicit message register from c. |
| 157 | retired | former streaming StoreStructuralField; rejected (use tag 78 mode 2) |
| 158 | retired | former bounded-slice BorrowAt; rejected (tag 145 carries optional element count value id) |
| 159 | CpuSupports | architecture byte (0 x86-64, 1 AArch64), then ISA catalog feature tag byte |
| 160 | ElementViewRead | shared structural argument + index value id + length value id + obligation id + structural path within the element |
| 161 | ScalarSelect | condition value id + when_true value id + when_false value id |
| 162 | ScalarClassify | value id |
| 163 | ScalarDeclassify | value id + optional service id |
| 164 | ReclassifyStorage | structural argument |

<!-- scalar-secrecy-tags -->
| Tag | ScalarSecrecy | Meaning |
| --- | --- | --- |
| 0 | Public | Ordinary public scalar value |
| 1 | Secret | Classified secret scalar value (`Secret<T>`) |

<a id="direct-call-kinds"></a>

<!-- direct-call-kind-tags -->
| Tag | Direct call kind | Fields after the kind byte |
| --- | --- | --- |
| 1 | Call | callee machine id + counted value ids + scalar term list + proof term list + obligation id list + crash routes |
| 2 | CallUnit | callee machine id + counted value ids + scalar term list + proof term list + counted structural arguments + counted claim transfers + obligation id list + crash routes |
| 3 | CallStructuralScalar | callee machine id + counted value ids + scalar term list + proof term list + counted structural arguments + counted claim transfers + obligation id list + crash routes |
| 4 | CallStructural | callee machine id + counted structural arguments + counted claim transfers + obligation id list + crash routes + counted selected evidence bindings |
| 5 | CallStructuralWithScalarArguments | callee machine id + counted value ids + scalar term list + proof term list + counted structural arguments + counted claim transfers + obligation id list + crash routes + counted selected evidence bindings |

<a id="structural-store-modes"></a>

<!-- structural-store-mode-tags -->
| Tag | Structural store mode | Meaning |
| --- | --- | --- |
| 0 | Vacant | non-streaming store into vacant storage |
| 1 | ReplaceDiscardable | non-streaming replacement of intact discardable storage |
| 2 | ReplaceDiscardableStreaming | streaming replacement of intact discardable storage |

Tag 142 selects wrapping 16-bit addition (0), wrapping 16-bit subtraction
(1), a two-input shuffle (2), wrapping 16-byte unsigned addition (3),
signed 16-bit minimum (4), signed 16-bit greater-than mask (5), bitwise
128-bit and (6), bitwise 128-bit and-not (7, computing `(!left) & right`),
wrapping 32-bit unsigned addition (8), unsigned 16-byte dot product to four
32-bit unsigned lanes (9), bitwise 128-bit xor over two 64-bit lanes (10),
carryless 64-bit multiply fold over two 64-bit lanes (11), signed 16-bit
absolute difference (12), wrapping 16-bit multiplication (13), 16-byte table
shuffle (14), bitwise 128-bit or over 16 bytes (15), wrapping 32-bit signed
addition (16), wrapping 32-bit signed multiplication (17), wrapping 32-bit
signed subtraction (18), saturating narrowing of two `i32x4` inputs to
`i16x8` (19), concatenation of two `u8x8` inputs to `u8x16` (20), saturating
narrowing of two `i16x8` inputs to `u8x16` (21), byte equality mask over 16
bytes (22), signed byte greater-than mask over 16 bytes (23), bitwise
128-bit and over 16 bytes (24), bitwise 128-bit and over `u32x4` (25),
bitwise 128-bit and-not (`!mask & value`) over `u32x4` (26), bitwise 128-bit
xor over `u32x4` (27), bitwise 128-bit or over `u32x4` (28), interleave low
32-bit lanes over `u32x4` (29), interleave high 32-bit lanes over `u32x4`
(30), interleave low 64-bit halves over `u32x4` (31), interleave high
64-bit halves over `u32x4` (32), wrapping 16-byte unsigned subtraction (33),
unsigned 16-byte minimum (34), unsigned 16-byte maximum (35), 32-bit equality
mask over `u32x4` (36), signed 32-bit greater-than mask over `i32x4` (37),
signed 16-bit high multiply over `i16x8` (38), signed 16-bit saturating
rounding doubling high multiply over `i16x8` (39), wrapping 2-lane 64-bit
unsigned addition over `u64x2` (40), wrapping 2-lane 64-bit unsigned
subtraction over `u64x2` (41), signed 16-bit maximum over `i16x8` (42),
16-bit equality mask over `i16x8` (43), wrapping 4-lane 32-bit unsigned
subtraction over `u32x4` (44), unsigned saturating 16-byte addition over
`u8x16` (45), unsigned saturating 16-byte subtraction over `u8x16` (46),
signed saturating 16-byte addition over `u8x16` (47), signed saturating
16-byte subtraction over `u8x16` (48), signed saturating 8-lane 16-bit
addition over `i16x8` (49), signed saturating 8-lane 16-bit subtraction over
`i16x8` (50), unsigned saturating 8-lane 16-bit addition over `i16x8` (51),
unsigned saturating 8-lane 16-bit subtraction over `i16x8` (52), signed
16-byte minimum over `u8x16` (53), signed 16-byte maximum over `u8x16` (54),
unsigned 8-lane 16-bit minimum over `i16x8` (55), unsigned 8-lane 16-bit
maximum over `i16x8` (56), signed 4-lane 32-bit minimum over `i32x4` (57),
signed 4-lane 32-bit maximum over `i32x4` (58), unsigned 4-lane 32-bit
minimum over `u32x4` (59), unsigned 4-lane 32-bit maximum over `u32x4` (60),
unsigned 16-byte rounding average over `u8x16` (61), unsigned 8-lane 16-bit
rounding average over `i16x8` (62), unsigned 8-lane 16-bit high multiply over
`i16x8` (63), pairwise signed 16-bit multiply-add from `i16x8` to `i32x4`
(64), 64-bit equality mask over `u64x2` (65), signed 64-bit greater-than
mask over `u64x2` (66), 16-byte right-align extraction over `u8x16` (67,
followed by a count byte from 0 through 15), interleave low 32-bit lanes over
`i32x4` (68), interleave high 32-bit lanes over `i32x4` (69), interleave low
64-bit halves over `i32x4` (70), interleave high 64-bit halves over `i32x4`
(71), bitwise 128-bit and/and-not/or/xor over `i32x4` (72..75), bitwise 128-bit
or/xor over `i16x8` (76..77), bitwise 128-bit and/and-not/or/xor over `u16x8`
(78..81), bitwise 128-bit and/and-not/or/xor over `i8x16` (82..85), bitwise
128-bit and-not over `u8x16` (86), unsigned 8-byte rounding average over `u8x8`
(87), zero-extending 8-byte addition to `i16x8` (88), zero-extending low 8-byte
addition from `u8x16` to `i16x8` (89), zero-extending high 8-byte addition
from `u8x16` to `i16x8` (90), widening unsigned 8-byte multiply to `u16x8` (91),
wrapping 16-lane 16-bit addition over `i16x16` (92), wrapping 16-lane 16-bit
subtraction over `i16x16` (93), pairwise signed 16-bit multiply-add from
`i16x16` to `i32x8` (94), wrapping 8-lane 32-bit addition over `i32x8` (95),
wrapping 8-lane 32-bit subtraction over `i32x8` (96), wrapping 8-lane 32-bit
multiplication over `i32x8` (97), saturating pair pack from `i32x8` to `i16x16`
(98), saturating pair narrow from `i16x16` to `u8x32` (99), wrapping 32-byte
addition over `u8x32` (100), wrapping 32-byte subtraction over `u8x32` (101),
bitwise XOR over `u8x32` (102), bitwise AND over `u8x32` (103), bitwise OR over
`u8x32` (104), lane-wise unsigned minimum over `u8x32` (105), lane-wise unsigned
maximum over `u8x32` (106), lane-wise byte equality mask over `u8x32` (107),
per-128-bit-lane low word interleave over `i16x16` (108), per-128-bit-lane high
word interleave over `i16x16` (109), per-128-bit-lane saturating pair pack
from `i32x8` to `i16x16` (110), per-128-bit-lane low doubleword interleave over
`i16x16` (111), per-128-bit-lane high doubleword interleave over `i16x16` (112),
per-128-bit-lane low quadword interleave over `i16x16` (113), per-128-bit-lane
high quadword interleave over `i16x16` (114), per-128-bit-lane saturating pair
narrow from `i16x16` to `u8x32` (115), unsigned 16-bit greater-or-equal compare
over `u16x8` (116), unsigned 16-bit greater-than compare over `u16x8` (117),
unsigned 16-bit halving subtraction over `u16x8` (118), signed 16-bit per-lane
variable shift over `i16x8` (119), unsigned 16-bit per-lane variable shift
over `u16x8` with signed `i16x8` shift counts (120), a pair of `i16x4` inputs
each repeated across both quadwords of its own 128-bit lane of an `i16x16`
result (121), a pair of `u8x16` inputs joined into one `u8x32` in linear
order (122), wrapping signed 16-bit multiplication over `i16x16` (123), Q15
rounding high multiplication with saturation over `i16x16` (124), per-128-bit-lane
low doubleword interleave over `i32x8` (125), per-128-bit-lane high doubleword
interleave over `i32x8` (126), per-128-bit-lane low byte interleave over
`u8x32` (127), per-128-bit-lane high byte interleave over `u8x32` (128),
per-128-bit-lane low 16-bit byte-pair interleave over `u8x32` (129), or
per-128-bit-lane high 16-bit byte-pair interleave over `u8x32` (130), or a byte shuffle within each 128-bit half of a `u8x32` (131).
For selector 131, bit 7 clears the byte and the low nibble selects a byte
from the corresponding half.
Selector 133 computes bitwise AND over eight 32-bit lanes. For selector 135,
each right-hand lane selects a left-hand lane using its low three bits. SIMD
mask compress and expand compose these selectors with decoded shuffle and
zero-fill controls.
Selectors 150 through 157 interleave the low or high halves of two `u8x16`
inputs. Each pair selects low then high, with groups of one byte (150, 151),
two bytes (152, 153), four bytes (154, 155), or eight bytes (156, 157).
Selectors 158 and 159 compute unsigned saturating addition and subtraction
over `u8x32`. Selector 160 concatenates two `i32x4` halves into an `i32x8`.
Selectors 161 through 165 interpret each byte of two `u8x32` inputs as signed
for saturating add, saturating subtract, minimum, maximum and greater-than.
Results are raw bytes, with 255 for true and 0 for false. Selector 166
computes `(~left) & right` over `u8x32`.
Selectors 167 through 177 operate on `u16x16` in order of wrapping add,
subtract, multiply, saturating add and subtract, unsigned minimum and maximum,
equality, AND, OR and XOR. Selectors 178 through 184 operate on `i64x4` in
order of wrapping add and subtract, equality, signed greater-than, AND, OR
and XOR. Comparisons return unsigned lanes of the same width, with all bits
set for true and all bits clear for false.
Selectors 185 through 194 apply the same word operations as 167 through 177
to `u16x32`, omitting equality. Selectors 195 through 199 apply wrapping add,
subtract, AND, OR and XOR to `i64x8`. Selectors 200 through 208 apply wrapping
add and subtract, saturating add and subtract, signed minimum and maximum,
AND, OR and XOR to `i8x64`.
These selectors have no immediate operand.
A shuffle encodes eight index bytes in result order. Indices 0 through 7
select from the left input and indices 8 through 15 select from the right.
Tag 143 selects arithmetic right shift of `i16x8` (0, followed by a count byte
from 0 through 15), 8-byte widening (1), 8-byte saturating narrowing (2),
zero-extended 4-word load (3), 4-byte widening (4), 4-byte saturating
narrowing (5), 8-word wrapping absolute value (6), arithmetic right shift of
`i32x4` (7, followed by a count byte from 0 through 31), 4-word signed
widening to `i32x4` (8), 4-dword saturating narrowing to `i16x4` (9), 3-channel
16-lane AoS-to-SoA deinterleave (10), 3-channel 16-lane SoA-to-AoS interleave
(11), 4-channel 16-lane AoS-to-SoA deinterleave (12), 4-channel 16-lane
SoA-to-AoS interleave (13), 4-byte widening with horizontal duplication to
`i16x8` (14), rounding arithmetic right shift of `i32x4` (15, followed by a
count byte from 0 through 31), low 4-word widening of `i16x8` to `i32x4` (16),
high 4-word widening of `i16x8` to `i32x4` (17), 4-channel 8-lane SoA-to-AoS
interleave (18), 16-byte sign-bit movemask to `[u32; 1]` (19), logical left
shift of `u32x4` (20, followed by a count byte from 0 through 31), logical
right shift of `u32x4` (21, followed by a count byte from 0 through 31),
16-byte little-endian load to `u32x4` (22), logical left shift of `i16x8` (23,
followed by a count byte from 0 through 15), logical right shift of `i16x8`
(24, followed by a count byte from 0 through 15), logical left shift of `u64x2`
(25, followed by a count byte from 0 through 63), logical right shift of
`u64x2` (26, followed by a count byte from 0 through 63), 16-byte wrapping
signed absolute value (27), 4-dword wrapping signed absolute value (28),
logical left byte shift of `u8x16` (29, followed by a count byte from 0
through 15), logical right byte shift of `u8x16` (30, followed by a count
byte from 0 through 15), 4-lane 32-bit immediate shuffle of `u32x4` (31,
followed by an 8-bit control mask byte from 0 through 255), logical left shift
of `i32x4` (32, followed by a count byte from 0 through 31), logical right shift
of `i32x4` (33, followed by a count byte from 0 through 31), 4-dword sign-bit
movemask to `[u32; 1]` (34), 2-qword sign-bit movemask to `[u32; 1]` (35),
unsigned saturating rounding narrowing right shift of `u16x8` to `u8x8` (36,
followed by a count byte from 0 through 8), arithmetic right shift of `i16x16`
(37, followed by a count byte from 0 through 15), arithmetic right shift of
`i32x8` (38, followed by a count byte from 0 through 31), 16-byte unsigned
widening to `i16x16` (39), 8-word signed widening to `i32x8` (40), signed-to-unsigned
saturating rounding narrowing right shift of `i16x8` to `u8x8` (41, followed by a
count byte from 0 through 8), horizontal integer reductions to `[u32; 1]` (42
`vaddv_u8x16`, 43 `vuminv_u8x16`, 44 `vumaxv_u8x16`, 45 `vaddv_i16x8`, 46
`vsminv_i16x8`, 47 `vsmaxv_i16x8`, 48 `vuminv_u16x8`, 49 `vumaxv_u16x8`, 50
`vaddv_i32x4`, 51 `vsminv_i32x4`, 52 `vsmaxv_i32x4`, 53 `vuminv_u32x4`, 54
`vumaxv_u32x4`), or 16-byte little-endian byte loads/stores and vector
reinterpretations (55 `vload_le_i16x8`, 56 `vstore_le_i16x8`, 57
`vload_le_u16x8`, 58 `vstore_le_u16x8`, 59 `vload_le_i32x4`, 60
`vstore_le_i32x4`, 61 `vstore_le_u32x4`, 62 `vcast_u16x8_to_i16x8`, 63
`vcast_i16x8_to_u16x8`, 64 `vcast_u32x4_to_i32x4`, 65 `vcast_i32x4_to_u32x4`),
or 256-bit lane splits of `u8x32` (66 per-128-bit-lane low-eight-byte
zero-extension to `i16x16`, 67 per-128-bit-lane high-eight-byte zero-extension
to `i16x16`, 68 low 128-bit lane to `u8x16`, 69 high 128-bit lane to `u8x16`),
or 8-byte unsigned widening to `i32x8` (70).

Selector 71 shifts `i32x8` logically right by a count byte from 0 through 31.
Selector 73 shifts `i16x16` left by a count byte from 0 through 15.
Selectors 72 and 74 reinterpret `i32x8` and `i16x16` respectively as `u8x32`.
Selector 75 reads 32 unsigned bytes as eight consecutive little-endian signed
32-bit integers. Selectors 76 and 77 reinterpret `u64x2` as `u8x16` and vice
versa. Selectors 78 and 79 extract the low and high halves of `i16x16`,
and 80 and 81 do the same for `i32x8`. Selector 82 takes signed wrapping
absolute values over 32 raw bytes. Selectors 83 and 84 reinterpret `i8x32`
as `u8x32` and vice versa. Selector 85 computes the 32-byte sign-bit movemask of
`u8x32` into `[u32; 1]`. Selector 86 shifts `i16x16` logically right by a count
byte from 0 through 15. Selector 87 reinterprets `u8x32` as `i16x16`. Selectors
72, 74 through 85, and 87 have no immediate operand.

ElementViewRead encodes one structural argument with shared borrow access.
Its path selects the view descriptor. The counted path after the obligation
selects a scalar leaf within the element using record fields and literal
indexes. Both path counts are mandatory. A zero count selects the whole
descriptor or the whole scalar element, respectively.

Catalog ordering events use `RegisterAccess` (tag 121) with an absent optional
service id and no scalar operands or result. Their `u16` identities are 0x500
(x86 LFENCE), 0x501 (SFENCE), 0x502 (MFENCE), 0x503 (A64 full-system DMB LD),
0x504 (DMB ST), and 0x505 (DMB SY). The exact identity fixes the target and
ordering mask; these are not aliases for ordinary `AtomicFence`. Unknown
identities, service-bearing encodings and invented operands reject. Execution
still needs an explicitly supplied compatible environment; wire admission
supplies neither that environment nor access authority. The authority-free
register event 0x506 is a CPU pause hint with no scalar operands or result, and
event 0x509 (`CpuNop`) is an explicit architectural no-op with no scalar
operands or result. Authority-free AArch64 processor timing-state events are
0x50a (`Aarch64ReadDit`: `mrs Xt, DIT`, no operands, `u64` result), 0x50b
(`Aarch64EnableDit`: `msr DIT, #1`, no operands, unit result), 0x50c
(`Aarch64RestoreDit`: `msr DIT, Xt`, one `u64` operand, unit result), and 0x50d
(`Aarch64SpeculationBarrier`: `sb`, no operands, unit result).
Events 0x507 and 0x508 prefetch a checked byte sequence for temporal and
streaming reads respectively. Their only payload is the sequence place id.

A byte-sequence operand is `u8` 2 + whole source structural argument + length value id,
or `u8` 1 + source place id + structural access + structural path + field id
+ length value id. Tag 0's retired whole-place operand rejects. Whole operands
retain the same place, access and path as their exact length observation; no
projection is inferred from the root's declaration. Other operand tags reject.
A view-field store uses tag 100 with an optional predicate obligation id (`0`
absent, `1` + obligation id present); retired tag 106 rejects. Its decoder
never infers a proof from an unqualified store or interprets equality's tag
105 as a field store.

Tag 80's retired whole-place element-length payload rejects; tag 112 retains
the complete operand without reinterpreting old source identities.
Tags 51 (retired literal field row) and 67 (retired scalar-only record
operand) reject; their payloads are not reinterpreted as current forms. Tags
73, 74, 76, 87, 89, 90, and 116 (retired primitive read/store split forms,
now collapsed into tags 62 and 43) reject the same way. Tags 71 and 72 are unassigned. Every other tag absent from the table rejects as an
unknown operation tag. The direct-call (`33` kinds `4` and `5`) selected evidence binding is: result type
id + result case id + `u32` guarded position + callee obligation id + callee
term id + output field string + callee proposition id + instantiated
proposition id + output evidence term id + result substitution (`u8`: 0
absent; 1 + `u32` argument position + callee result place id + caller result
place id) + counted argument substitutions (`u32` proposition argument
position + `u32` callee scalar parameter position, strictly increasing by
argument position) + validity record (result place id + counted proposition-dependency
place ids + evidence interface + counted interface-dependency place ids) +
`u32` expected use count + counted uses (target machine id + `u32` input
position + target requirement proposition id + target evidence term id +
source evidence term id + instantiated proposition id + target parameter
place id + caller result place id).

The result bits in the operation flags and the operand bytes nested in
tag-68, tag-83 and tag-33 (kinds 4 and 5) rows each use the corresponding table below.

<!-- operation-result-tags -->
| Tag | Operation result | Fields after the tag |
| --- | --- | --- |
| 0 | Unit | — |
| 1 | Scalar | value declaration |
| 2 | Structural | structural operation result |

<a id="record-field-operands"></a>

<!-- record-field-value-tags -->
| Tag | Record field operand | Fields after the tag |
| --- | --- | --- |
| 1 | Scalar | value id + optional obligation id |
| 2 | Structural | structural argument |
| 3 | Uninitialized | — |
| 4 | PendingScalar | unqualified zero value id |

<!-- outcome-result-substitution-tags -->
| Tag | Outcome result substitution | Fields after the tag |
| --- | --- | --- |
| 0 | Absent | — |
| 1 | Present | `u32` argument position + callee result place id + caller result place id |

## Terminator rows

A terminator row is a `u8` tag followed by its fields.

<!-- terminator-tags -->
| Tag | Terminator | Fields after the tag |
| --- | --- | --- |
| 1 | retired | former Jump with trivial discards; rejected |
| 2 | Return | edge id + value id + counted affine cleanup actions |
| 3 | retired | former Conditional; rejected |
| 4 | Crash | edge id + `u8` cause (1 Trap, 2 Abort) + counted propositions + counted claim ids |
| 5 | retired | former ReturnUnit with trivial discards; rejected |
| 7 | retired | former ReturnUnitPartialAffine; rejected |
| 8 | retired | former ReturnUnitNominalAffine; rejected |
| 10 | retired | former Jump with residual discards; rejected |
| 13 | ReturnUnit | edge id + counted affine cleanup actions |
| 14 | Jump | edge id + target block id + counted value ids + scalar term list + proof term list + counted structural arguments + counted affine cleanup actions |
| 15 | Conditional | condition value id + successor edge + successor edge |
| 16 | StructuralCase | source place id + structural subject path + counted case successors (edge id + target block id + case id + counted field ids + counted structural arguments + counted affine cleanup actions) |
| 17 | ExternalCompletion | edge id + boundary machine id + `u8` completion kind (1 ProcessExit; others reject) + counted value ids + counted structural arguments + obligation id list + counted frontier claim ids |
| 18 | ReturnStructural | edge id + source place id + counted bindings (claim id + structural path relative to the returned value) + counted affine cleanup actions |
| 19 | InvokeNoNormal | edge id + `bool` static-reach presence (when present `u32` binder) + `bool` required-contract presence (when present contract id) + callee machine id + counted scalar value ids + scalar term list + proof term list + counted structural arguments + counted claim transfers + obligation id list + crash routes |
| 20 | EliminateEmpty | edge id + source place id + structural observation path (a final case segment selects its payload namespace) |
| 21 | PrivilegeExit | edge id + machine-control service id + interrupt-control service id + `u8` kind (0 InterruptReturn, 1 SystemReturn, 2 InterruptReturnFullContext, 3 SystemReturnFullContext) + counted value ids + optional structural argument (`restored_registers`, present iff kind is full-context) |

Jumps, returns and successor edges all carry one counted list of affine cleanup
actions; there is no separate residual-discard form. A `DiscardResidual`
action retains place, ordered structural path, and exact subtree type;
ownership validation reconstructs the complement rather than trusting the list.

The affine cleanup actions a terminator carries are a closed `u8` space:

<!-- affine-cleanup-action-tags -->
| Tag | Affine cleanup action | Fields after the tag |
| --- | --- | --- |
| 1 | DiscardRoot | place id |
| 2 | DiscardResidual | residual discard |
| 4 | RetireHome | place id |
| 6 | InvokeOwned | structural argument + structural type id + machine id + counted claim transfers + obligation id list |

Retired borrowed-cleanup tags 3 and 5 reject. The owned subject keeps its exact
access and path; receiving checks its selected machine, claim transfers and
requirements at the cleanup edge and action ordinal.

## Machine rows

Marker 287 combines these public-call and observation records with
explicit structural qualification changes, normalized service schemas, provider
selections, entry commitments, complete callable catalogs and installation-bound
service rows. Marker 266's float-conversion integer carriers remain intact.
Every earlier format rejects before its payload is interpreted.

Marker 265 distinguishes entry field observations (scalar tags 42–44) from
ordinary field observations. It keeps the selected public-call, operational,
context and write-summary data of the preceding format. A decoder rejects
marker 264 before interpreting its payload as this format.

Marker 264 additionally retains each selected invocation's public contract
identity separately from its executable machine. Its declaration contract
retains the exact closed conformance application; decoding checks that the
call, public header and selected method describe that same application. The
operational bounds and call acknowledgements introduced by marker 263 remain
present. Earlier markers reject before payload decoding.

Marker 263 retains each callable's declared suspension and blocking bounds as
optional Boolean fields, followed by `declared_must_suspend`,
`declared_must_block`, and `declared_must_crash` flags, and then its published
suspension and blocking flags. Omission uniformly means Never; a `?` clause sets
`May` and a bare clause sets `Must`.

Each machine also stores a counted, strictly increasing list of call formations
after its block-entry claims. A site is tag 0 and an operation identity, or tag
1 and an edge identity. Each row then stores acknowledgement origin (0 authored,
1 compiler-generated), suspend and block modality tags
(`u8`: 0 Never, 1 May, 2 Must), whether the original call has a
legal suspension position, and an optional tail-callee machine identity. The
callee is present only for a source call whose frame reuse became a jump; its
loop head carries the callable's parameter list. Other calls name their
callee on their operation or terminator. Missing acknowledgement metadata means
no source markers. Duplicate sites or a site naming no call reject.

Acknowledgements do not encode a suspension crossing, alter the published
envelope, or enter normalized callable identity. The module retains them for
checking and audit; its semantic bytes therefore change when they change.
Actual suspension still owes its independent continuation, loan and storage evidence.

A boundary declaration stores its counted runtime parameter-order tags after
the optional attachment and before scalar parameter types: `u8` 0 selects the
next scalar, 1 the next structural parameter. Unknown tags, missing entries, and
lane-count mismatches reject. Reordering a valid roster changes the semantic
identity even when the parameters have identical physical shapes.

The checked callable attachment begins with a 32-byte commitment to its complete
declared service surface, followed by its checked machine declaration, method
arguments and execution tag. This binds the owning package, claims, service
reach and synchronous entries as well as the signature. Native admission matches
the supplied service schema to this commitment before using its permissions;
matching parameter types alone is insufficient.

An element-view region is a required `u8` tag: `0` means the whole
collection and carries no payload; `1` means a representation byte
region and carries start value id, end value id, and obligation id, in that order;
`2` means the whole captured representation and carries its source-length value
id and count-fit obligation id. Its count
conversion and validity are reconstructed from both element declarations and
the source descriptor, never supplied as unchecked stride constants.
Unknown tags and truncated payloads reject. The source structural argument
encodes place id, structural access, and counted structural path before the
element type id. Neither bounds nor target stride is a producer-supplied wire
constant; the verifier reconstructs them from the exact source and element.

`ElementViewWrite` encodes the destination place, counted structural path,
index value, stored value, length value, and obligation id, in that order.
An empty path denotes the scalar element itself. The path is part of semantic
identity and independently selects the destination leaf; its bounded carrier
contributes range clauses to the operation's index obligation.

Module bytes start with `PSITERM\0`, the `u16` format and vocabulary
markers (see [Section identities](#section-identities)), then
[six packed tables](#flat-tables-in-format-346). The declarations table
begins with a Boolean presence flag and, when present, the entry callable.
The entry callable uses its ordinary machine-or-boundary tag and identifier
encoding. An absent default entry requires empty root-service reach; it does
not authorize implicit selection of another retained machine.

A `Reference` type is stored pointer data. Element and byte view descriptors
with access `Some(access)` likewise retain their stored permission ceiling;
access `None` denotes a canonical view occurrence whose access is on the
parameter or operation. A borrowed parameter of stored descriptor type lends
that descriptor's original storage address. A canonical view parameter
transports the descriptor value. An owned stored-descriptor arrival transports
its words by shared copy or exclusive transfer, independently of ownership of
its backing. Projection, live-loan and current-backing checks remain separate;
these roles provide no read permission from write-only access.

The indexed theorem root row encodes a checked-machine declaration, `u32` ensure
ordinal, `u32` evidence source position, `u32` carrier identity-table index,
counted canonical mathematical proof evidence bytes, then counted `u32` assumption
positions. A mathematical carrier row encodes a `u32` identity-table index and
counted canonical carrier-key bytes.

The Id formation catalog follows mathematical carriers. It encodes a counted
row list followed by one counted mathematical proof evidence. Each row contains
`u32` identity-table indices for the source owner and exact carrier, the `u32`
declaration position in the shared proof evidence signature, a counted list of
`(u32 start, u32 end)` source occurrence positions in capture order, then a
counted list of subject-carrier identity-table indices. An empty roster has an
empty proof evidence.

The shared proof evidence checks a closed `TwoZero : Two` judgment under its
complete signature. Each listed declaration is a transparent type-valued
function over the retained subject telescope. Its body reduces to the actual
kernel `Id` constructor after those lambdas. This checks formation; it proves
neither endpoint equality nor a runtime value correspondence. Like other carried
proof evidence records, decoding checks only the catalog's canonical shape and does not
run the kernel; source-bound receiving replays the signature check and the
reduction to `Id`, and additionally compares the shared signature and ordered application
judgments with roots supplied independently by the checked-source authority.
Owner labels and source positions alone supply no such authority. Same-compile
lowering encodes the completed checked plan without repeating those decisions.

The checked-machine declaration encodes the machine, state and semantic-declaration
identity-table indices, counted parameter identity-table indices, callable and
result identity-table indices, the 32-byte contract commitment, then a Boolean
specialization flag. When set, the flag is followed by template and template-callable
identity-table indices and the 32-byte specialization commitment. Each identity-table
index is a `u32`. Mathematical proof evidence records use the `PSICORE\0` format described
below; a carrier key uses that same format with the claimed type as both judgment
roots. Canonical decoding of either row grants no theorem or carrier law;
reuse of producer judgments follows the host's exact-artifact trust decision.

The quotient catalog retains nominal formations and executable copy/call joins.
A call join names the public machine, representative machine and call occurrence,
then its structural-input relations and result relation. Scalar actuals use the
ordinary scalar call lane. Correspondence checking judgments, selected theorem
schemas and automatic/selected implication evidence remain source-side and are
not serialized here. Marker 171 replaced the earlier proof-row catalog layout.
Marker 182 retains that quotient layout, the folded constant closure, and
caller-activation claim establishment and release operations under vocabulary
130, together with the indexed theorem and mathematical-carrier tables above.
It adds whole-value access lifecycle plans independently of field-view plans,
including their selected-provider or compiler-primitive execution obligation.
Each compiler lifecycle retains the exact profile-supply requirement coordinate as well
as its result type, independently projected exact nominal owner and callable
identity. Receiving joins that coordinate to both identities; matching a
profile's shape does not identify its issuer. Source proof/admission authenticates
the projection itself; these consistency joins do not replace it.

Section 15 field plans encode each accessor as a boundary id and a `u8`
operation (0 read, 1 take, 2 write, 3 swap). The validated placement's
Stable scalar field (tag 1) carries its `u16` transfer width, four Booleans
in read, take, write, swap order, and exposure. A repeated region (tag 5)
uses the same four Booleans after its observation model and before exposure.
Every Boolean must be 0 or 1. Only Stable regions admit swap, and External
regions cannot grant both read and take. The access fingerprint uses
`omega.access-plan.v6` and the placement commitment uses
`omega.placement-plan.authoritative.v2` for the revised field encoding.

Lifecycle plans retain every represented schema field in normalized access-slot
order, including inaccessible fields. Erased and zero-byte children stay in
semantic custody but have no image entry; field-view accessors are not the
whole-value image roster.
Boundary and dynamic scalar results retain their complete qualification sets.
Access-reference formation retains a Boolean resident-source discriminator after
its source path. When true, two structural-field IDs identify the source owner's
base and length fields, followed by two structural-domain IDs for its Granted
and Resident roles. The field roles come from the authenticated core declaration,
not field positions or an initialization call elsewhere in the module.
False retains the ordinary declared-RAM meaning.
These are source contract coordinates, not authority: execution must join the
original resident claim, exact P/T plan, backing and admitted supply. Reference
formation and loan retirement neither initialize content nor create vacancy.
Older markers are rejected before their payload is read.

<!-- module-table-order -->
| # | Module table | Row |
| --- | --- | --- |
| 1 | entry callable | optional entry machine (`DECLARATIONS`) |
| 2 | identity catalog | identity roster and package owner arena (`IDENTITIES`) |
| 3 | theorem parameters | counted theorem parameter rows (`PROOFS`) |
| 4 | theorem applications | counted theorem application rows (`PROOFS`) |
| 5 | theorem citations | counted theorem citation rows (`PROOFS`) |
| 6 | indexed theorem roots | counted cited theorem root rows, above (`PROOFS`) |
| 7 | mathematical carriers | counted closed carrier keys, above (`PROOFS`) |
| 8 | Id formations | counted rows and one shared mathematical proof evidence, above (`PROOFS`) |
| 9 | scalar qualification catalog | the eight counted catalog tables above (`DECLARATIONS`) |
| 10 | quotient catalog | the canonical quotient catalog (`DECLARATIONS`) |
| 11 | folded constant closure | optional primary target and counted selected-realization dependencies, below (`DECLARATIONS`) |
| 12 | scalar applications | counted source-owned scalar application rows (`DECLARATIONS`) |
| 13 | structural types | counted structural type declarations (`DECLARATIONS`) |
| 14 | structural referent identities | counted identity-only pointer targets (`DECLARATIONS`) |
| 15 | structural domains | counted structural domain declarations (`DECLARATIONS`) |
| 16 | structural qualification changes | counted explicit structural casts, below (`DECLARATIONS`) |
| 17 | services | counted service declarations (`DECLARATIONS`) |
| 18 | root service reach | counted concrete service ids, then counted installation reach dependencies (`DECLARATIONS`) |
| 19 | access-view plans | counted checked joins of domain policy, layout and semantic-field correspondence (`DECLARATIONS`) |
| 20 | access lifecycle plans | counted whole-value access demand rows, below (`DECLARATIONS`) |
| 21 | access-view inputs | counted access-view input rows (`DECLARATIONS`) |
| 22 | reborrow restored call uses | counted restored-use rows (`DECLARATIONS`) |
| 23 | boundary machines | counted boundary machine declarations (`DECLARATIONS`) |
| 24 | calling signatures | counted boundary-to-declaration ABI associations (`DECLARATIONS`) |
| 25 | declaration ABIs | counted exact declaration applications and storage/telescopes, below (`DECLARATIONS`) |
| 26 | calling policy requests | counted ordered explicit policy applications, below (`DECLARATIONS`) |
| 27 | normalized service schemas | counted canonical declaration/application keys and complete service surfaces, below (`DECLARATIONS`) |
| 28 | program entry contracts | counted target, actual entry machine, exact schema application and physical source digest rows (`DECLARATIONS`) |
| 29 | selected providers | counted target/schema and distinct provider declaration/semantic/application coordinates, below (`DECLARATIONS`) |
| 30 | provider exports | counted provider export rows (`DECLARATIONS`) |
| 31 | opaque representations | counted exact selected carrier applications, below (`DECLARATIONS`) |
| 32 | unoptimized behavior | counted pre-optimization behavior rows (`DECLARATIONS`) |
| 33 | external providers | counted external provider conformances (`DECLARATIONS`) |
| 34 | provider candidates | counted provider candidate rows (`DECLARATIONS`) |
| 35 | provider instance requirements | counted required provider-instance rows (`DECLARATIONS`) |
| 36 | runtime callable catalog | counted contracts, descriptors and complete envelopes, below (`DECLARATIONS`) |
| 37 | float-meaning projections | counted projection rows (`DECLARATIONS`) |
| 38 | float-meaning equalities | counted equality rows (`DECLARATIONS`) |
| 39 | proposition declarations | counted proposition declaration rows (`PROOFS`) |
| 40 | scalar predicate definitions | counted rows of `u32` declaration identity-table index + counted strictly increasing `u32` erased type ordinals + counted parameter value declarations + body (`u8` tag 1 followed by a proposition, or tag 2 followed by a `u32` ordinal in the erased list) (`DECLARATIONS`) |
| 41 | proposition applications | counted proposition application rows (`PROOFS`) |
| 42 | evidence terms | counted evidence term rows (`PROOFS`) |
| 43 | evidence contract lanes | counted evidence lane rows (`PROOFS`) |
| 44 | proof-output invocations | counted proof-output call rows (`PROOFS`) |
| 45 | proof recursive components | counted recursive component rows (`PROOFS`) |
| 46 | closed conformance applications | counted conformance application rows (`PROOFS`) |
| 47 | suspension rows | a bare `u32` call-plan count, then counted suspension call sites, then counted suspension call plans (`DECLARATIONS`) |
| 48 | scalar block invariants | the counted invariant rows above (`PROOFS`) |
| 49 | operation crash contracts | counted operation crash contract rows (`PROOFS`) |
| 50 | public declaration contracts | counted exact selected-call contracts and closed applications (`DECLARATIONS`) |
| 51 | target layout applications | counted complete checked policy alternatives (`DECLARATIONS`) |
| 52 | native layout catalog | counted nominal records and complete native reports, below (`DECLARATIONS`) |
| 53 | boundary application demands | counted exact requirement/application rows (`DECLARATIONS`) |
| 54 | callback applications | counted checked registrar occurrences (`DECLARATIONS`) |
| 55 | installed interrupt registrations | counted exact installation, registrar and callback rows, below (`DECLARATIONS`) |
| 56 | boundary application candidates | counted checked bodies for closed applications (`DECLARATIONS`) |
| 57 | task activation demands | counted task activation demand rows (`DECLARATIONS`) |
| 58 | per-value packages | counted schemas, counted openings, counted operation sites (`DECLARATIONS`) |
| 59 | assembly linear disposals | counted `(machine_id, parameter_id)` rows (`PROOFS`) |

Format 346 partitions these tables across the six-table flat header (`IDENTITIES`, `DECLARATIONS`, `PROOFS`, plus `MACHINES`, `BLOCKS`, and `OPERATIONS` for machines). Legacy dynamic dispatch was retired at marker 319 and has no wire table.

A schema holds its public record storage ID and a counted list of abstract
storage type IDs in hidden-parameter order. Schemas are sorted by record ID.
An opening holds a machine ID, public record ID, structural argument for the
subject, and counted witness type IDs in the same parameter order. Independent
openings have fresh IDs. A separate opening of a copied value can retain the
complete tuple when replay establishes the live copy at its uses.
Opening indices are zero-based. A site holds a machine ID, operation ID and
event. Sites are sorted by the machine and operation pair. The catalog forms
part of the program fingerprint.

<!-- package-event-tags -->
| Tag | Package event | Fields after the tag |
| --- | --- | --- |
| 1 | Construct | Counted concrete witness type IDs in parameter order |
| 2 | Project | Opening index (`u32`), structural field ID |
| 3 | Invoke | Opening index (`u32`) |
| 4 | Store | Opening index (`u32`), destination structural field ID |

Marker 298 encodes each service method’s declared caller-stack bound as a
little-endian `u64` after its blocking flag and before its termination flag.
Zero denotes an absent bound. A positive value counts bytes.

Marker 258 stores each normalized service schema as its module identity-table
indices for the source declaration and full applied owner, followed by the
service surface. Within this section the first occurrence of each exact
surface starts with its nonzero local trait-name index. Later occurrences
write zero in that field followed by the zero-based `u32` schema row of the
first definition, with no further surface bytes. Self, forward and indirect
references and repeated inline definitions are noncanonical. Equality covers
the complete encoded surface, including local identity order, not the two
module keys. References share only the definition: selection and admission
still use the referring row's own keys. Logical declaration commitments
continue to include every full definition. Charge a reference for the
defining surface bytes and restored owner names before later validation
processes the logical row, even when the reader shares its storage.

The surface carries its own one-based identity table
(zero is absent), original package owner, ordered receiver applications and
ordered methods. Its counted identity texts preserve their interned order and
cannot repeat. Each receiver retains its application, declaring trait/package,
type and lifetime arguments, and exact requirement list. A method retains its
completion, name and declaring owner/package, requirement and parameter/result
types, all entry/result domain claims, authority flows, service reach,
synchronous invocations, suspension/blocking and termination guarantees, and
termination premises with their subjects, projections and establishment routes.
A method's ordered parameter type identities are followed by the 32-byte
commitment to its complete declared type signature. Counts use `u32`; identity
references and strings use their ordinary encodings, with one local reference:
inside the published schema, a zero-length method owner means the nonempty
text at the surface’s `trait_name` slot. A different owner is written literally;
a literal equal to that slot is noncanonical. The method package tag and digest
remain independent even when the names match. The checked input surface and
logical declaration commitment use the full owner text. A reader that copies
the referenced text charges those bytes to the load account before copying.

A program entry row carries target text, the actual entry machine id, schema
declaration/application indices, and the established 32-byte physical-source
commitment. A selected provider row carries target text, a `u8` composition
mode (`1` fused, `2` independent), and those schema indices, then distinct
provider nominal declaration and semantic identity indices,
optional full application, optional package, and declaration custody. They
refer to exactly one normalized schema application. Duplicate choices, absent
identities and inconsistent package custody reject. These rows describe the
checked source and Build choices; accepted package policy and execution
permission remain separate admission inputs.

External provider rows now retain an optional sealed native meaning immediately
after their optional numeric intrinsic. Its `u8` outer tag is `1` for hosted
operations, `2` for fixed-image operations, and `3` for Wasm operations. Hosted
`u8` tags are `2` for console byte write and `4` for core process exit.
Tag `3` designated a byte reader that trapped on input failure and must be
rejected. Standard input now uses the [checked reader](../../../../../../wiki/spec/resources/bounded_input.md)
with a recoverable error result. Tag `1`, formerly console process exit, also
rejects. Fixed-image tags are `1`
program-storage entry and `2` retained-suffix start. Wasm tags are `1`
memory grow, `2` atomic wait32, `3` atomic wait64, `4` atomic notify, `5`
atomic-cell wait64, and `6` atomic-cell notify.
These meanings require an intrinsic binding and cannot coexist with a numeric
meaning. The source classifier establishes them; native realization consumes
the retained meaning rather than recognizing a declaration's name.

Marker 238 requires the explicit prerequisite/result role byte after the
subject of every integer-range and predicate condition, together with complete
public returned-borrow regions in boundary declarations. Completion rows require
the named calculation to finish and carry no role byte. Earlier 236 and 237
layouts lack one of these requirements and reject rather than supplying a
default role or inferring a returned-borrow region.

Marker 236 additionally retains the remaining source type-parameter count in
each callable header, as a `u32` after the checked-body flag and before the
compiler-evaluation presence flag. This is declaration arity, not invocation
arity: captured generic parameters are still counted, and emitting a closed
specialization does not establish that its original declaration is nongeneric.
The count carries no execution authority. Marker 235 has no such field and is
not wire-compatible.

Marker 235 combines the physical declaration-owner eligibility and complete
logical ABI census with retained compiler-evaluation facts. Its bytes are not
compatible with either standalone marker 233 or standalone marker 234.

The compiler-evaluation facts are retained independently of executable
signature availability. Each callable header contains either a deferred refusal
or its declaration custody, effective service reach, suspension/blocking flags,
body-local termination judgment, entry-premise flag, linear-use and pure
invocation refusals, and normalized package-selection requests. An invocation
refusal can accompany checked custody and selection requests. Build checks
those requests with its existing provider admission. Pure evaluation also
requires an eligible root and reached bodies. The proof scope retains
successful recursive components with exact member and operational-call ordinals,
and pending target-condition owners. Calling policy instances name their exact
proof declaration independently of their optional emitted callable.

In format 346 the evaluation byte in a proof callable header is 0 for a
nonempty refusal, 1 for a nonempty explicit display name, or 2 to reuse
the resolved callable's identity text. Use 2 exactly when those bytes
match. A receiver charges the restored name against the load budget.
Success (1 or 2) continues with the custody tag. Package custody (tag 1)
uses the enclosing header's required package, with no second package
field. Producers reject unequal owners before encoding. Other custody
tags, selection requests and synchronous targets are unchanged. The
proof-reuse digest still projects local identities independently.

These records describe checking results; decoding grants no invocation,
provider or package authority. Before evaluation, admission composes the actual
target/provider/static-binder closure, verifies recurrent edges against the
retained whole-component proof, fences pending conditions and rechecks package
requests against the live authority. A single-use admission is bound to that
artifact, target, declaration and complete installed provider selection.

Marker 227 separates declaration ABIs from boundary invocation contracts. An
ABI row retains its nonzero `u64` application id, exact requirement and complete
declaring-application identity-table indices, ordered non-callback static
operands (`u32` declared ordinal, `u8` kind, identity-table index), ordered
generic formals, Product-default eligibility, and a storage result. Operand
kinds are type, const, value, machine, implementation and proposition (tags
`0` through `5`). A generic formal retains its declared ordinal, kind and
optional nominal callback-binder id. Only those callback actuals are excluded
from the ABI key; phantom operands and other machine operands remain exact.
The compact application id is checked against the complete retained key.

A result begins with a success Boolean. Successful ABI storage contains counted
parameter rows (structural type, optional callback-backing structural type,
access), an optional structural result type and
the complete native telescope. A refusal contains its diagnostic string and
remains dormant until consumed. Boundary associations retain the exact ABI id
or their deferred refusal; selected callback implementations and invocation
admission remain on their own boundary/callback application records.

Marker 229 separates pointer transport from a formal's represented callback
backing. A represented formal names its exact direct physical carrier after
the ordinary loan shell; another stored reference remains a leaf, not an
implicit dereference itinerary for callback writes. An abstract borrowed pointee may have no storage declaration:
its checked foreign-reference descriptor survives, but no empty record or
private-slot geometry is invented for it. Owned formals require storage;
omitting or substituting the backing of a represented formal rejects at ingress.
Identity-only referents retain a separate boundary-opaque declaration Boolean;
ordinary identity-only nominal pointers cannot claim that abstract exemption.

Explicit policy requests preserve checked-input order and all checked purposes.
Each retains its declaration identity result, diagnostic display label and
instance-list result. Each instance names its complete declaring application,
exact machine-or-boundary policy callable result and ordered ABI-id-list result.
Instance-list refusals retain a counted nonempty diagnostic-string list; other
refusals retain one nonempty string. A missing selection never decodes as an
empty successful policy request. These records describe checked declarations,
not execution or provider authority.

Marker 227 also retains a counted selected-opaque roster. Each row names its
opaque and carrier structural ids, their exact portable storage identity-table
indices, and the existing target-independent selected
application: portable opaque/carrier/conformance identity strings, `u64` report
fingerprint, 32-byte Source-v4 commitment, counted identity-preimage bytes,
`u16` schema version, origin/lifecycle/copy tags, and 32-byte selected-application
commitment. V1 origin and lifecycle tags are both `1` (named conformance and
inert storage); copy is `1` for placement-only and `2` for checked semantic
copy. Ingress checks both existing commitments against the retained fields.
Ingress also checks those exact storage joins, complete field/case contracts
and retained native-layout provenance, ignoring only freshly allocated member
ids and intentionally distinct nominal custody. These consistency checks do not
grant Build selection authority. The relation is selected once; its carrier
retains all target-layout alternatives.
Native boundary materialization records exact occurrence roots rather than
inferring selected-carrier custody from equal physical shapes.

Every structural field encodes its field id, identity-table index and relevance
tag, then an optional declared inline-carrier type id, followed by its field
kind. The optional id uses tag `0` for absence and `1` followed by the type id.
It is a declaration dependency, not another owned payload. Scalar/byte field
projections use this exact association, never a unique equal-shape search.
The field retains its full inline predicate; it must imply the declared
carrier's restriction, and read, store and handback obligations still use the
full field predicate. Erased, atomic and structural-child fields cannot use
this association to acquire an ordinary standalone scalar presentation.

Marker 226 introduced the native-layout catalog alongside semantic storage. Its ordered
record roster equals the complete structural record inventory. Each row encodes
the structural type id, nominal data, selected policy and semantic-argument identity-table indices
(`u32`, zero denotes absence), then counted nominal fields and realizations.
Each field carries its structural field id and declaration identity-table index
in semantic field order. Natural records have no policy or authored realization.
The semantic-argument identity names the exact layout argument independently of
the data declaration and policy roles. Private slots must name that same argument;
an incidental agreement between slots cannot establish the owning argument.
An absent semantic argument remains inert for records with no private slots;
it cannot satisfy the role of any selected private-slot application.

A realization encodes an optional target input (deployment string, `u64` pointer
size and alignment, Boolean endianness), followed by the full normalized layout
report and counted private-slot demands. Invariant policies retain exactly one
untargeted report; target-dependent policies retain the exact ordered semantic
alternative roster with identical target facts, extent and alignment.

The report stores its `u64` Schema fingerprint, counted entries, optional counted
`u64` offsets, optional `u64` size and `u64` alignment. Entries carry a field
identity string, optional `u64` member identity, and a placement tag. Tag `0`
encodes `At(offset)` and tag `2` encodes `Bits(container, container_width,
destination_lsb, source_lsb, width)`. Numeric payloads are `u64`. Tag `1` is
retired and receiving rejects it.

Each private demand retains the complete portable selected application, slot,
layout-owner and callback-requirement identity strings, plus a counted list of
placements using the same tags and payloads as field entries. Marker 239 replaces
the previous single offset with this list. Every fragment belongs to the same
sealed callback source; target closure checks complete pointer-bit coverage.
The selection stores declaration, trait, semantic, layout and requirement
identities, the `u64` Source-v4 application fingerprint, 32-byte commitment and
counted Source-v4 identity preimage. Ingress verifies that preimage and exact
slot roles; a hash alone is not declaration authenticity. Reports preserve native
layout identity without reconstructing Source. They do not independently grant
callback placement, access authority or proof of non-overlap: those obligations
remain with the receiving native callback closure. Complete data-application
layout identity and slot-owning plan identity remain distinct.

Marker 199 task demands carry canonical callable/entry identity indices, exact
requirement package ownership, specialization commitment, signature storage
types, the root frame identity, the reachable frame graph and checked suspension
crossings. Each frame stores a counted list of alternative states; each state
stores its resident values and a counted list of alternative staged-call
argument lists. Native storage is the maximum over those alternatives, not
their concatenation. Values use tag `0` for Unit, `1` for a scalar, and
`2` for a bundle-local structural declaration. The bundle retains its own
structural declarations and identity-only referents, followed by checked
target-layout extent/alignment alternatives. Layout rows have no fabricated
module machine coordinates. Old flat-frame payloads reject rather than being
read as the new state/crossing grammar. External ingress rejects missing or
duplicate identities, absent root/callee frames, invalid structural references,
incomplete layout alternatives and truncated payloads. Provider coverage and
target storage composition remain the receiving Omega join's responsibility.

A access lifecycle row encodes its boundary machine id, optional target
layout input, then `u8` execution kind (`0` selected provider, `1` compiler
primitive; other tags reject). Every access lifecycle plan is a `View` over
an `Extent` owner, so neither single-variant discriminant is encoded on the
wire. A compiler primitive adds a Boolean profile-type presence and, when
present, its structural type id, followed by counted profile requirements.
Compiler primitives require that exact borrowed type at initialization's third
input or extraction's second input. Extraction re-observes read supply on the
same original resident; the profile does not recreate backing or content
custody. This is signature metadata, not a completed profile-call receipt.
Compiler primitives cannot fall back to an ordinary provider or host handler.
The schema structural type id and counted image field ids follow, then the
storage-role coordinates: extent structural type id, base and length field ids,
and Granted domain id. These roles come from the source-authenticated
core declaration, not a consumer's recognition of names or record shape. Three
`u32` identity-table indices follow: policy, policy-plan machine, and schema. The complete
normalized domain-policy and independent layout/correspondence payloads follow,
using the same checked-join representation as an access-view plan, without the
view carrier or accessor table. The source `AccessPlan` is not a layout container.
Policy encoding retains unrestricted versus empty establishment/reader/writer
sets, concrete-machine versus requirement callable identity, exact semantic
region paths, observation demands and required reach. Layout geometry and
provider supply remain separately identified. Changes to these encoded fields
require explicit codec/version migration, not reinterpretation of an old plan
commitment under new defaults. Rows are
strictly ordered by boundary id. These rows describe demanded operations;
they establish neither provider selection, backing, profile authority, nor
successful initialization. A checked adapter selected statically does not
create an external lifecycle demand.

The folded constant closure encodes a presence Boolean and optional counted
UTF-8 primary target, then a counted dependency list. Each dependency encodes,
in order: counted UTF-8 target, `u32` requirement identity index, 32-byte
normalized provider-plan commitment, and a candidate-presence Boolean. A present
candidate adds boundary machine id, checked machine id and `u32` selecting
declaration identity index, in that order. An absent candidate retains the
existing primitive intrinsic route; it creates no checked-body candidate.
Dependencies are strictly ordered and unique. Targets and referenced identity
strings are nonempty; commitments are nonzero. Structural admission rejoins
present candidates to the exact checked catalog. Receiving realization closure
checks reconstruct complete canonical plan inputs and bind the primary target;
the wire commitment alone grants no provider installation or authority.

A boundary-application row carries its nonzero operation id, a `u32` declaration
identity index, a counted UTF-8 overload identity, an optional package identity,
and counted static arguments. A Boolean marks package presence. Only a present
package carries a 32-byte digest, which must contain at least one nonzero byte.
No arguments is the canonical empty application. Each argument starts with a
`u8` category and a `u32` binder ordinal. Tag `1` carries a `u32` type identity
index. Tag `2` carries a `u32` declared carrier identity index followed by the
value type identity and canonical value encoding as counted UTF-8 strings.
All three text fields must be nonempty. Rows are strictly ordered by operation
id, each naming one existing operation. Arguments have contiguous zero-based
binder ordinals.
The roster is semantic input, not a provider-selection or realization receipt.

A callback application carries a `u32` checked occurrence number, nonzero
registrar machine id, nonzero
registrar operation id, `u32` static-machine binder ordinal, counted UTF-8
canonical requirement identity, counted UTF-8 binder-selected calling-owner
application, optional inbound boundary identity, published 32-byte contract
commitment, entry-admitted Boolean, and selected checked-machine declaration.
The calling owner can be a child of the requirement's declaring trait; keeping
both prevents a sibling's calling policy from being used for this registration.
Rows are strictly ordered by occurrence number. Requirement and calling-owner
identities and commitments are nonempty, and the registrar names an existing
boundary call. Marker 240 retains the calling owner; earlier markers reject.
Several callback applications may share a registrar operation. Occurrence numbers
are local to the producing compilation and remain stable under pruning; they
are not source arena handles and alone authorize nothing.

Marker 253 combines the installed-interrupt registration table and Id formations with provider
declaration/receiving roles, input lifetimes, target layout inputs and separate
source and destination relocation profile requirements. The table follows
callback applications. Both independently extended 252 layouts and earlier layouts reject at the header.
The registration table is counted even when empty. Each row encodes, in order:
owning machine id, operation id, installer boundary id, control service id, registrar boundary id,
registrar nominal identity, registrar-owner nominal identity, receiving and
declaring registrar application strings, counted registrar argument strings,
counted registrar lifetime strings, registrar requirement string, slot nominal
identity, 32-byte slot commitment, counted slot canonical bytes, and counted
callback applications in the ordinary callback row format above. Rows are
strictly ordered by owning machine id and operation id. Nested callback occurrence numbers share the
ordinary callback namespace; they must remain unique and belong to that exact
installation machine and operation. Slot bytes must match their commitment. The control
service must name the core operation's exact required service and occur in its
published contract. These records retain checked associations; they do not grant
native execution or hardware publication authority.

The checked boundary execution byte retains tag 0 for Provider and tag 3 for
AccessView (tags 1, 2, 4, and 5 are retired and reject on decode). Tags 6–9 name
StaticInterruptInstall, StaticInterruptContext,
StaticInterruptBeginCompletion and StaticInterruptFinishCompletion, respectively.
Semantic format marker 274 adds tag 10, HostedPrimitive, followed by a `u8`
operation (`0` ProcessExit; other operations reject), then the canonical public requirement's `u64` boundary
id. The primitive is a Machine boundary with its own checked source declaration
and callable identity; the linked requirement remains a distinct Trait boundary.
Receiving authenticates the exact compiler-owned core declarations and their
complete signature, reach, crash and progress correspondence, and independently
proves that the actual result type is empty. The link preserves the canonical
terminal observation without supplying target realization or execution authority.
Semantic format marker 275 adds tag 11, NumericPrimitive, with no additional
tag payload. The boundary's numeric-intrinsic field retains the exact portable
operation and format. Receiving authenticates the sealed core declaration,
callable, generated entry state, scalar signature and complete contract. For
IEEE comparisons this includes both directions of the Boolean result's
equivalence to the IEEE predicate. The marker supplies no target execution
authority: settlement retains the exact target-table realization and its ISA
and floating-control obligations, and receiving checks these against the
authenticated boundary and canonical method schema.
Tag 12 names the issued layout target snapshot. Tag 13 carries an owned
activation operation byte (0 for park, 2 for prepare, 3 for step_fixed, 4 for resume, 5 for park_shared, 6 for park_mutable, 7 for open_lease, 8 for lease_get, 9 for lease_get_mutable, 10 for resume_lease, 11 for step_fixed_progress, 12 for step_split, and 13 for step_split_progress). Other values reject. Publication
and reply handles are created by checked source, not by a wire operation. A park is a
checked specialization of core's `activation.omg` park, not an installable host
import. Its owned request and result share the same closed reply type.
Tags 14, 15, 16, and 18 (legacy run custody primitives) are retired and reject
on decode.
Tag 17 names StaticInterruptArrivalFrame, with no additional tag payload. It
borrows the captured 21-word x86-64 hardware arrival frame for an active
`Pending` interrupt acknowledgement.
Tag 19 names AlphaConsoleReadByte and tag 20 names AlphaConsoleWriteByte, each
with no additional tag payload; they designate the target-sealed AlphaBootstrapV5
scalar stream primitives (`0x11 READ` and `0x12 WRITE`) admitted only on
`alpha_bootstrap`.
Tag 21 names CoreResident and carries a `u8` operation byte (0 for `initialize`,
1 for `initialize_pinned`, 2 for `move_out`, 3 for `destroy_take`, 4 for
`borrow_shared`, 5 for `borrow_mut`, 6 for `borrow_pinned_mut`, 7 for
`pinned_as_ref`, 8 for `stack_backing_open`, 9 for `stack_backing_close`, 10 for
`borrow_slice`, 11 for `borrow_slice_mut`, 12 for `adopt_zeroed`, 13 for
`zero_initialize`, 14 for `retire_plain`, 15 for `relocate`); other values
reject.
Tag 22 names CoreResidentPinnedFieldMut and carries an owner `StructuralTypeId`
followed by a `StructuralFieldId` designating the checked in-place mutable field
projection of a `PinnedMut` view.
Tag 23 names CoreEach and carries a `u8` operation byte (0 for `empty_quantity`,
1 for `retire_empty_quantity`, 2 for `from_one_quantity`, 3 for
`into_one_quantity`, 4 for `split_quantity`, 5 for `merge_quantity`, 6 for
`empty`, 7 for `retire_empty`, 8 for `from_one`, 9 for `into_one`, 10 for
`split`, 11 for `merge`, 12 for `shift_left`, 13 for `shift_right`, 14 for
`borrow_one`, 15 for `borrow_one_mut`, 16 for `sparse_empty`, 17 for
`sparse_retire_empty`, 18 for `sparse_from_one`, 19 for `sparse_from_range`,
20 for `sparse_into_range`, 21 for `sparse_merge`, 22 for `sparse_split_one`,
23 for `sparse_borrow_one`, 24 for `sparse_borrow_one_mut`); other values
reject.
Other tags reject. Earlier formats reject at the header, before any table is
decoded. Marker 275 retained the structural qualification rows and marker 273's
machine-contract account of public result lifetimes. It refused formats 271,
272, 273 and 274 before payload interpretation, using vocabulary marker 135
and the existing artifact transport envelope.

Semantic format marker 276 adds proposition tag 19 for typed float-meaning
clauses. Basic numeric arithmetic retains its complete result-meaning equation,
including the exact semantic operation, format and ordered operands. Vocabulary
marker 136 distinguishes this clause family. Earlier semantic formats,
including 275, reject before table decoding. The native terminal-input record
uses `OMGNTI31`; `OMGNTI30` is retired. The mathematical proof evidence envelope
and proof-system marker remain unchanged because this adds no proof rule.

One predecessor marked 277 added whether a boundary requirement's service
row is installation-bound; the combined marker 286 retains that distinction. A Boolean after its fixed service reach distinguishes
an abstract selected row from an ordinary pinned requirement ceiling, including
when either is empty. An installation-bound requirement has no fixed service
contribution; its published ceiling remains the selected row's finite upper
bound. Root installation dependencies must name such requirements. Earlier
semantic formats reject before table decoding.

The float-conversion predecessor with semantic format marker 278 and vocabulary
137 added typed integer operands to float-result contract clauses. Operand tag 2 carries an ordinary scalar term whose signedness
and width must match the exact `FloatSemantics::from_integer` catalog signature.
Calls substitute this input with their other scalar actuals; it is not an IEEE
projection or a new float source class. Receiving validates the full equation,
including the integer carrier. Marker 287 and vocabulary 142 combine
these operands with complete callable and installation contracts. Native input
record `OMGNTI39` retains the semantic module's strict current header. Earlier
semantic schemas reject before payload decoding. This adds no arithmetic proof
rule or execution authority.

Semantic format marker 279 retains complete domain access rules and the exact
declaration identities of their subjects, cases and fields. It also retains
the initial-state identity of a closed callable's specialization template.

The combined semantic format marker 286 retains transparent scalar predicate definitions
beside the proposition-declaration table. Each row carries its exact declaration
identity-table index, an ordered counted list of scalar input declarations, and
the body proposition. Rows strictly increase by declaration identity; inputs
strictly increase by value identity. Receiving rejects missing or duplicate
declarations, duplicate inputs, unsupported qualified inputs and bodies that
refer outside their own formal scope. The lowered-form checker forms the body
under those arbitrary inputs without assuming the proposition or its conjuncts;
it discharges arithmetic through the ordinary scalar-operation proof rules.
These rows are definitions, not callable machines or evidence of their bodies.
Earlier semantic formats reject before table decoding.

Semantic format marker 286 combines complete callable/service/provider contracts,
exact source/header/body and installation identities, and scalar predicate
bodies with integer-result conversions, exact casts and integer-to-IEEE-float
predicates (proposition tags 20, 21 and 22). It also retains by-value nominal
cleanup: an exact optional cleanup selection on each structural declaration,
action tag 6 for owned invocation, operation tag 140 for consuming decomposition,
and cleanup invocation sites identified by their edge and action ordinal.
Stored callable selection and invocation retain operation tags 138 and 139.
Formats 282 through 285 do not supply this combined schema; they reject before
payload interpretation, along with older layouts.

Vocabulary marker 142 distinguishes the combined semantics. The native
terminal-input record uses `OMGNTI39` and rejects predecessor schemas
`OMGNTI33`, `OMGNTI35`, `OMGNTI36`, `OMGNTI37` and `OMGNTI38`, as well as other stale versions. Calling applications
retain an optional exact semantic formal for dispatch-only table use rather
than the retired omitted-prefix count. Proof-system marker 9 separately
records the integer-to-float representability rule and proof evidence tag 32,
which the stored proof evidence decoder reads; it does not change the `PSICORE` envelope.
Proof-system marker 10 adds proof evidence tag 33, `StructuralCaseExhaustion`:
a leaf concluding that a theorem's sum input is in one of its cases. Readers
reject a proof evidence record under marker 9 or earlier, so a saved program with one
must be rebuilt; the semantic format marker is unchanged.
Proof-system marker 11 adds proof evidence tag 34, `IntegerMultiplyOrder`:
two child nodes (`nonnegative`, `relation`) concluding `a * b <= a * c` or
`b * a <= c * a` over mathematical integers from `0 <= a` and `b <= c`.
Readers reject a proof evidence record under marker 10 or earlier; the semantic format
marker is unchanged.
Proof-system marker 12 adds proof evidence tag 35, `IntegerMathRemainderZero`:
a counted list of child nodes (equality substitutions and divisibility premises)
concluding `dividend % d == 0` (or `0 == dividend % d`) over mathematical integers.
Readers reject a proof evidence record under marker 11 or earlier; the semantic format
marker is unchanged.

Native record `OMGNTI39` also retains the classified `IntegerAggregate` ABI
case for Darwin non-HFA composites. It distinguishes their whole-eight-byte
stack slots from scalar packing through saved native inputs and commitments.
This physical class adds no portable semantic operation or proof rule.

The archived native derivation format stored optional operation evidence separately
from the immutable Psi bytes. Native record `OMGNTI39` appended an optional counted
byte string after its retained native bindings. The string is an operation-evidence
companion with magic `PSIOEVD\0`, `u16` format marker 4, `u16` vocabulary marker,
32-byte module semantic fingerprint and a `u32` seal count followed by one 32-byte BLAKE3
commitment and one packed columnar body. The commitment covers the concatenation of
the canonical 32-byte seal fingerprints in row order (empty input for zero rows).
Readers reconstruct every fingerprint and check the commitment before accepting
any seals, including when unpacking a single machine for the ledger. Count must
fit the actual columns; the fixed header does not authorize count-sized allocation.
Inside the packed body, unique propositions are stored
once in canonical first-seen compact ULEB128 form, followed by columnar seal metadata (`machine`,
`obligation`, `identity`, `proof_system_marker - 1`, `bit_bytes_len`, `literal_bytes_len`),
hybrid recent/global and prefix-shared hypothesis pool references, concatenated Necula-Rahul POPL '01
Oracle-Based PCC bitstreams (0 bits when 1 rule/premise choice applies, `ceil(log2(N))` bits for
`N`-way choices, top-down and bottom-up deterministic conclusion synthesis, and child-order flip on
binary transitivity/substitution rules), and concatenated compact literal streams. Seal order and all
hypothesis orders are preserved, and readers reject format marker 3 or earlier.
The existing `psi-obligation-evidence-fingerprint\0` domain and fingerprint
preimage remain unchanged.

#### Oracle-PCC v3 compact scalar-term tags

Within the `PSIOEVD\0` format 4 compact literal streams, scalar terms use canonical
single-byte prefix tags up to nesting depth 32, paired with a single-byte compact
integer-type code (`0..=4` unsigned `u8`..`u128`, `5..=9` signed `i8`..`i128`,
`10` `addr64`, `11` `addr32`, `12` unbounded unsigned, `13` unbounded signed, and
`14`..`16` plus shortest-form `uleb128` bit width for non-standard fixed unsigned,
fixed signed, or address widths; standard widths reject under `14`..`16`).
Signed 64-bit compact integer literals use zigzag `uleb128` encoding. Tag `255` (`0xFF`)
is the canonical escape to a full `ScalarTerm` term table and is valid only when the
term is not eligible for tags `0..=17` (unsupported form, integer literal outside
`u64`/`i64`, non-compact integer type, or nesting depth `> 32`); emitting `0xFF` for
any compact-eligible term fails closed with `NonCanonicalEncoding`. Tags `18..=254`
are unassigned and reject.

<!-- oracle-compact-scalar-tags -->
| Tag | Form | Payload |
| --- | --- | --- |
| 0 | Value (integer) | compact integer type + `uleb128` nonzero `ValueId` |
| 1 | Integer (unsigned) | compact integer type + `uleb128` unsigned literal (`<= u64::MAX`) |
| 2 | Integer (signed) | compact integer type + zigzag `uleb128` signed literal (`i64::MIN..=i64::MAX`) |
| 3 | Boolean(false) | none |
| 4 | Boolean(true) | none |
| 5 | Value (boolean bits) | `uleb128` nonzero bit width + `uleb128` nonzero `ValueId` |
| 6 | BooleanNot | compact `ScalarTerm` operand |
| 7 | BooleanEqual | compact `ScalarTerm` left + compact `ScalarTerm` right |
| 8 | IntegerEqual | compact integer type + compact `ScalarTerm` left + right |
| 9 | IntegerLessThan | compact integer type + compact `ScalarTerm` left + right |
| 10 | IntegerLessOrEqual | compact integer type + compact `ScalarTerm` left + right |
| 11 | ExactIntegerAdd | compact integer type + compact `ScalarTerm` left + right |
| 12 | ExactIntegerSubtract | compact integer type + compact `ScalarTerm` left + right |
| 13 | ExactIntegerMultiply | compact integer type + compact `ScalarTerm` left + right |
| 14 | ExactIntegerDivide | compact integer type + compact `ScalarTerm` left + right |
| 15 | ExactIntegerRemainder | compact integer type + compact `ScalarTerm` left + right |
| 16 | IntegerWiden | compact source integer type + compact target integer type + compact `ScalarTerm` operand |
| 17 | IntegerExactCast | compact source integer type + compact target integer type + compact `ScalarTerm` operand |
| 255 | Escape (`0xFF`) | full `ScalarTerm` term table; rejected if the decoded term fits tags `0..=17` at current depth |

Receiving checks bounded counts, complete framing, canonical encodings and seal
fingerprints. These records supply no producer trust or execution authority.
The caller separately supplies authorization for the exact canonical artifact;
attachment checks each seal's module, execution site and goal. When a seal
names an unknown machine or obligation, the reader reports `UnownedSeal`
with both IDs. Receipt does not require proof-kernel replay, as defined by
[publication and separate consumption](../../../../../../wiki/spec/terminal-psi/product.md#publication-and-separate-consumption).
Psi's semantic format and identity are unchanged by this companion.


A checked-machine declaration encodes `u32` identity-table indices for the
exact-owner machine, initial state and semantic declaration; counted `u32`
parameter-type identity indices; `u32` callable and result-type identity indices;
a 32-byte contract commitment; then the suspension and blocking Booleans and the
checked machine extension byte described below. A present
specialization encodes the template nominal identity, original template entry,
exact authored template callable and template semantic declaration (four `u32`
identity indices), then its 32-byte commitment. The original template entry is
distinct from the generated body's state and cannot be inferred from spelling
or parameter types. The callable is distinct from the template's nominal path
and the instantiated callable, so a sibling overload cannot supply issuer authority.
Required identities and commitments are nonempty. Each machine envelope encodes
an optional declaration immediately after its machine id; synthetic bodies may
omit it. A callback body must retain it, and native admission compares it to the
caller's selected body.

An ordinary machine's parameter and result type identities retain their declared
lifetime relation in one signature context. Its own lifetime binders use
`region(owner(schema),ordinal(...))`; elided inputs mint distinct binders and an
elided result uses the signature's unambiguous relation under
[returned-view elision](../../../../../../wiki/spec/language/lifetimes.md#returned-views). Captured
lifetimes retain their portable declaration owner instead of becoming invocation
binders. Binder names do not affect these identities. The contract commitment
uses these same complete type identities, so an input-related result promise
cannot compare equal to a caller-chosen promise merely because the executable
types have the same layout. These signature descriptions establish no runtime
region, backing or loan authority.

A boundary's optional checked callable adds its counted closed method arguments
and the checked boundary execution encoding above. Each compiler access
declaration requires exactly one matching lifecycle obligation row; deleting
that row cannot change the declaration into a provider-supplied boundary.

A candidate carries the same requirement and application encoding without an
operation id, followed by its selecting callable identity, optional selecting
package identity, optional target string, and the complete checked-machine
declaration above, including both specialization template identities when present.
Optional fields use a presence Boolean.
Identities and commitments are nonempty; candidates are strictly ordered by
their complete record and duplicates reject. Repeated calls share this catalog;
target selection does not alter it.

Semantic format marker 273 moves a public requirement's declared result lifetime
groups from each static method application onto the machine contract, encoded
as an optional list immediately after the contract's result. A selected call
reads them from its public header contract and a rigid call from the bodiless
requirement's own contract, so both routes bind their caller's loans from one
account. A body's contract leaves the list absent; its actual return origins
stay in the result's reference-source column. A 272 artifact rejects at the
header.

Semantic format marker 332 removes the unused `result_reference_regions` table;
a boundary's optional declared result lifetime groups remain encoded directly on
the boundary signature. Each group uses the
same counted input dependencies and counted canonical result paths as a selected
public method's declared lifetime group. Absence is an unavailable frontier;
a present group with no inputs promises a caller-chosen result. The lifetime
anchors retain loans but do not place provider-owned backing inside an input.

Semantic format marker 270 removes the legacy target-family catalog. A module's
optional entry names one retained executable machine; a bodyless boundary cannot
be a portable default root. There is no member roster, target-tag selection or
family supply tag to interpret. Ordinary callable tags remain `1` for a machine
and `2` for a boundary wherever the semantic vocabulary admits either kind.
Provider choice belongs to the Build companion and preserves exact requirement,
implementation and application identities. Older formats reject at the header;
the removed rows are not decoded or migrated into provider evidence.

A completion receipt's
path records current argument-relative custody, including conditional case
payload guards. Historical claim provenance remains separate: a claim moved
into a containing record need not still occupy its original entry path.
The call must settle the complete current owned roster at the selected paths;
the receipt neither recreates a claim nor grants boundary issuance. Earlier
markers are not reinterpreted under this layout.

Target layout applications follow the machine roster. A
record whose geometry remains target dependent uses structural shape tag `13`,
a nonzero layout-application `u32`, and its counted structural fields. It has
no packed or host-selected geometry in the portable artifact.

A record's or sum's invariant must survive its chosen physical layout. In Format 346,
structural shape tags `1` (packed record), `3` (sum), `10` (authored record), `13` (target
layout record), `14` (access view), `15` (accessor), and `22` (pending sum) unconditionally
carry their counted `requires` clauses as canonical propositions in authored order immediately
after the shape's ordinary fields or cases (zero clauses encodes as count `0`). Wrapper tags
`17`, `18`, and `23` are retired and reject fail-closed on decode. Each clause names its own
fields and cases, with `self` as place 1, under the
[structural access contract](../../../../../../wiki/spec/terminal-psi/structural_access.md#complete-record-construction).
This records the invariant; the receiving checker still proves construction,
replacement and consumption obligations independently of geometry.

A target layout application carries its nonzero `u32` id, represented and
semantic type ids, policy and plan identity indices, a counted list of target
inputs, and a counted list of matching realizations. Each input records the
target name, pointer size and alignment, case-tag size and alignment, and byte
order. Each realization repeats those target facts and carries the schema ABI,
common field arguments, retired numbers, storage size and alignment, and the
placements identified by represented field id. Each field argument retains the
represented and semantic field ids, key, optional stable number, size,
alignment, kind and layout source.

ABI 6 appends a counted list of pairs to a record realization. Each pair
contains the represented field ID followed by its overlay group as a `u64`.
A group applies only within this realization. Membership permits intersection
with another member's placed bits and supplies no value or access evidence.

ABI 4 describes records. ABI 5 appends the tag byte offset and width as
`u64`s and the counted cases. Each case row gives its represented and semantic
case ids, key, optional stable number, declaration ordinal, physical tag value,
payload field arguments and retired payload numbers. Numbered cases appear in
stable-number order. The ordinal joins each row to its declaration. A payload
field number belongs to its own case. Payloads in different cases can share
bytes. The receiver checks each field against its owner, verifies tag coverage,
range and uniqueness, and rejects overlap between simultaneously live regions.

Structural shape tag `22` names a pending sum. It carries its `u32`
application id, common fields, cases, and counted `requires` clauses (retired
wrapper tag `23` fails closed). Deployment selects the exact realization for its
target. Only that step gives executable storage the corresponding tag mapping.

The machine roster is strictly
ordered by machine id. A machine row is its machine id followed, in order, by
its assembly target requirement byte, its `assembly_verbatim` boolean flag,
an optional attachment structural type identity, counted parameter value
declarations, counted runtime parameter-order tags, counted structural parameters,
a ranked-cycle byte, a machine
result row, counted structural place declarations, counted invocation entry
claims, counted block-entry claim bindings, counted loan completions, the
declared service reach and published service ceiling, a closed reach
application, the published synchronous entries, counted content entry claims, counted content identity
reshuffles, counted content partition compositions, the entry block id,
counted block rows, and the machine contract.

Runtime parameter-order tags use the boundary declaration's vocabulary:
`0` scalar and `1` structural. Each tag consumes the next parameter of that
lane, preserving authored runtime order; both lane counts must match the machine
signature exactly. Erased formals occupy no tag. Structural parameter positions
remain lane-local proof and ownership coordinates, not ABI positions. Native
callback bridges read the combined order without revisiting source or matching
equal parameter types. This correspondence is part of semantic identity and is
checked on canonical reload.

| Machine row part | Fields |
| --- | --- |
| structural place declaration | place id + structural place kind |
| entry claim | claim id + input place id + structural path; strictly ordered by claim id |
| block-entry claim binding | claim id + owned block parameter place id + structural path; strictly ordered by claim id; names the arriving obligation without establishing one |
| service ceiling | counted service ids; the published ceiling is strictly ordered |
| synchronous entries | counted service ids, strictly ordered: the requirement identities of the callbacks and inbound entries control may arrive at before the machine returns ([direct synchronous invocation](../../../../../../wiki/spec/language/effects.md#direct-synchronous-invocation)); no parent closure |
| structural result declaration | place id + structural type id + structural multiplicity + counted domain identities + counted projected qualifications + counted reference result sources |
| reference result source | result structural path + source structural argument; strictly ordered by result path |
| machine contract | contract id + crash routes + counted erased scalar formal declarations + counted erased proof formals + counted requires propositions + counted ensures clauses + counted outcome-specific ensures |
| ensures clause | obligation id + proposition |
| outcome-specific ensure | result type id + result case id + `u32` outcome position + obligation id + proposition + outcome evidence |
| outcome evidence | `u8`: 0 absent; 1 + evidence term id + output field string |
| content entry claim | claim id + content structural place + counted claim content projections |
| content identity reshuffle | claim id + input content structural place + output content structural place + counted claim content projections |
| claim content projection | domain id + `u64` projection report fingerprint + content algebra |
| content conservation | content algebra + content term + content term |
| place substitution | source content structural place + target content structural place |
| content partition composition | producer operation id + `u64` source report fingerprint + counted source place declarations + source content conservation + counted input claim ids + counted place substitutions + derived content conservation; place kind 8 rejects inside the source places |

The ranked-cycle byte is 0 when the machine retains no ranking; otherwise a
ranked-SCC row follows:

<!-- ranked-scc-tags -->
| Tag | Ranked SCC | Fields after the tag |
| --- | --- | --- |
| 3 | Natural | counted integer-tuple cycle components |
| 4 | SynchronizationRetry | counted synchronization-retry cycle components |

A cycle component has counted block ranks (block id + rank tuple) and counted
rank edges (edge id + source and target block ids + successor rank tuple + rank
comparison). A rank tuple is a positive count followed by ordered pairs of
integer type and value id. Every row has the same arity and the same integer
carrier, sign and width at each position. Singletons use this same record.
Tuples compare lexicographically; a strict earlier component permits an arbitrary
formed suffix. Storage-arena coordinates are not encoded. The former singleton
layout at tag 2 is retired and rejects.

A synchronization-retry cycle component has counted member block ids (nonempty)
and counted internal retry edges (nonempty), where each edge carries its edge
id, source block id, target block id, and synchronization-retry kind tag.

Rank comparison tags follow:

<!-- rank-comparison-tags -->
| Tag | Rank comparison | Fields after the tag |
| --- | --- | --- |
| 1 | Preserving | — |
| 2 | Strict | — |

Synchronization-retry kind tags follow:

<!-- sync-retry-kind-tags -->
| Tag | Synchronization retry kind | Fields after the tag |
| --- | --- | --- |
| 1 | ControlFlow | — |
| 2 | ParkedWait | — |
| 3 | CompareExchangeContention | — |

<!-- machine-result-tags -->
| Tag | Machine result | Fields after the tag |
| --- | --- | --- |
| 0 | Unit | — |
| 1 | Scalar | value declaration |
| 2 | Structural | structural result declaration |

<!-- place-kind-tags -->
| Tag | Structural place kind | Fields after the tag |
| --- | --- | --- |
| 1 | Parameter | `u32` position |
| 2 | Result | — |
| 3 | TrivialAffineLocal | `u32` declaration ordinal + structural type id + `bool` construction presence (when true: root structural type id + `u64` construction index) |
| 4 | ByteSequenceLiteral | `u32` declaration ordinal + structural type id |
| 5 | ProviderAttachment | attachment structural type id + field id + boundary machine id |
| 6 | OperationResult | producer operation id + structural type id |
| 7 | retired | former TrivialAffineLocal with construction; rejected (tag 3 carries construction presence flag) |
| 8 | BlockParameter | block id + `u32` position |

Content rows share these closed `u8` spaces. A content structural place is
its version byte + root place id + counted segments. A structural place kind
byte inside a content row shares the place-kind grammar with tags 7 and 8 retired —
BlockParameter places are machine-local and reject at content positions:

<!-- content-structural-place-kind-tags -->
| Tag | Content structural place kind | Fields after the tag |
| --- | --- | --- |
| 1 | Parameter | `u32` position |
| 2 | Result | — |
| 3 | TrivialAffineLocal | `u32` declaration ordinal + structural type id + `bool` construction presence (when true: root structural type id + `u64` construction index) |
| 4 | ByteSequenceLiteral | `u32` declaration ordinal + structural type id |
| 5 | ProviderAttachment | attachment structural type id + field id + boundary machine id |
| 6 | OperationResult | producer operation id + structural type id |
| 7 | retired | former TrivialAffineLocal with construction; rejected (tag 3 carries construction presence flag) |
| 8 | retired | BlockParameter places are machine-local and reject at content positions |

<!-- content-place-version-tags -->
| Tag | Content place version | Fields after the tag |
| --- | --- | --- |
| 1 | Entry | — |
| 2 | Current | — |

<!-- content-place-segment-tags -->
| Tag | Content place segment | Fields after the tag |
| --- | --- | --- |
| 1 | Field | field name string |
| 2 | FixedIndex | `u64` index |
| 3 | Case | case name string |

<!-- content-algebra-kind-tags -->
| Tag | Content algebra | Fields after the tag |
| --- | --- | --- |
| 1 | IntervalSet | parameter string |
| 2 | Quantity | parameter string |

<!-- content-term-tags -->
| Tag | Content term | Fields after the tag |
| --- | --- | --- |
| 1 | Projection | domain id + `u64` projection report fingerprint + content structural place |
| 2 | Separate | counted content terms |

A closed reach application is a `bool` presence flag; when present it carries
the template identity index, the 32-byte template commitment, its operational
contract payload (below), the 32-byte specialization commitment, a counted declaration-kind roster, a counted
invocation telescope, the fixed service ceiling, a
counted `u32` dependency binder list, counted call rows, and counted forwarded
call rows. After the invocation
telescope, a `bool` marks a distinct capture receipt: template identity, 32-byte
template commitment, operational contract payload, 32-byte capture commitment, a counted declaration-kind
roster, and its counted telescope.
Dependency positions traverse capture slots before method-local invocation slots;
method invocation tuple comparisons use only the latter. A call row is an
invocation site (`u8` namespace: 0 operation, 1 external completion, 2 no-normal
invocation, 3 cleanup; followed by its nonzero `u64` identity, then a `u32`
action ordinal for cleanup only), a `u32` binder, and a `bool`
application presence flag followed,
when present, by the call application.

| Closed reach row | Fields |
| --- | --- |
| machine binding | `bool` nominal-requirement presence + requirement string when present + counted requirement declaration kinds + counted argument identity indices + upper-bound service ceiling + `bool` upper-bound suspension + `bool` upper-bound blocking + `bool` upper-bound trap + `bool` upper-bound abort + `bool` upper-bound terminates + `bool` selected suspension + `bool` selected blocking + `bool` selected trap + `bool` selected abort + `bool` selected terminates + selected identity index + 32-byte selected contract commitment + selected-reach service ceiling + optional callee machine identity + `bool` schema presence + schema template identity index and 32-byte schema template commitment when present |
| call application | callee machine id + 32-byte specialization commitment + counted reach arguments |
| forwarded call | call site (`0` operation id, `1` edge id) + specialized callee machine id + counted `(u32 callee_binder, u32 caller_binder)` pairs |

<!-- reach-parameter-tags -->
| Tag | Telescope parameter | Fields after the tag |
| --- | --- | --- |
| 0 | Type | argument string |
| 1 | Const | argument string |
| 2 | Proposition | argument string |
| 3 | Machine with an authored reach bound | machine binding |
| 4 | Machine with open reach | machine binding without its upper-bound service ceiling |

Tag 3 encodes an explicit empty bound as a zero-length service row. Tag 4
defers to the selected callable's published reach. The template commitment
binds the authored bound at each machine binder position, including whether
the bound was omitted and the exact service identities of a finite bound.

<!-- reach-argument-tags -->
| Tag | Reach argument | Fields after the tag |
| --- | --- | --- |
| 0 | Type | identity index |
| 1 | Const | identity index |
| 2 | Proposition | identity index |
| 3 | Machine | identity index + 32-byte contract commitment |
| 4 | Conformance | identity index + canonical value identity index |

### Deferred static reach summaries

The [deferred reach contract](../../../../../../wiki/spec/language/effects.md#static-callback-reach-dependencies)
requires published summaries to distinguish an open bound from every finite
bound, including empty. Preserve structural and nominal machine-binder origins,
and conformance projections keyed by evidence binder, exact requirement member
and substitutions. Closed applications retain the selected published contract
commitments and the resulting finite rows. Runtime callable ceilings stay finite;
an installed root cannot retain unresolved static projections.

Canonical identities include these distinctions. An old empty bound cannot be
reinterpreted as an open one. Schema, wire-field tables, commitments and codecs
move together, with exact round-trip and refusal coverage. Source omission alone
cannot recover an absent dependency from a previously published interface.

### Generic operational contracts

Invocation and capture receipts encode a 32-byte base template commitment,
then a suspension dependency, a blocking dependency, two per-cause crash
dependencies (`Trap`, `Abort`), and a termination divergence dependency. Each dependency
encodes its fixed Boolean and a counted list of strictly increasing `u32`
machine-binder positions. A true fixed contribution requires an empty list.
The `omega.machine-template.v5` commitment binds the base template identity,
complete telescope size and both dependencies.

A checked machine declaration retains its published suspension and blocking
Booleans after its 32-byte contract. An extension byte follows those Booleans.
Bit zero marks the existing specialization record. Bit one marks a crypto
round tag stored after that record, if any. The tags 1 through 7 identify
AES encrypt, AES last encrypt, AES decrypt, AES last decrypt, SHA-256 two
rounds, SHA-256 message 1, and SHA-256 message 2, in that order.
Closed machine bindings retain both requirement upper bounds and selected
public ceilings. Admission checks the selected contracts and evaluates callback
projections in capture-then-invocation order. Each call that can suspend
requires its complete live frontier and loan graph.

## Module declaration tables

The counted module tables that precede the machine roster carry the module's
declarations, custody evidence, and proof evidence indexes. Their rows are
byte-encoded exactly as below; a receiver decodes them with no access to
producer state and rederives every ordering rule.

### Structural declarations

| Row | Fields |
| --- | --- |
| structural type declaration | `bool` quotient-carrier presence + optional quotient carrier id + structural type id + `u32` interned identity + `u32` declaration identity + `bool` owns linear claim + `bool` no-code affine cleanup authority + `bool` descriptor cleanup + `bool` has erased lifetimes + structural multiplicity (`u8`: 1 unrestricted, 2 affine, 3 linear) + `bool` nominal cleanup presence + optional selected declaration identity (`u32`) and optional cleanup machine id + counted authorized consumers + structural type shape (tags `1, 3, 10, 13, 14, 15, 22` unconditionally carry counted `requires` clauses; retired wrapper tags `17, 18, 23` reject) |
| structural referent identity | structural type id + canonical closed-type identity string + `bool` foreign-reference descriptor role + `bool` boundary-opaque declaration role; no storage shape |
| structural field | structural field id + identity string + `u32` source declaration identity + binding relevance + structural field type |
| structural case | `u32` source declaration identity + structural case id + identity string + counted payload structural fields |
| structural domain declaration | domain id + semantic domain id + optional required memberships + complete-predicate-theory Boolean + `u32` identity-table index + carrier structural type id + `u32` subject declaration identity + optional predicate + optional byte predicate + optional content projection + optional establishment routes + optional domain access policy |
| optional content projection | `u8` 0 absent; `u8` 1 + projection domain id + `u64` projection report fingerprint + content algebra + content projection expression |
| structural establishment route | `u8` tag per the [domain establishment-route table](#domain-establishment-routes) |
| structural qualification change | machine id + edge id + `u32` structural argument ordinal + source place id + destination place id + counted qualification establishments (domain id + `u32` route index) |
| service declaration | service id + identity string + counted parent service ids |
| concrete root service reach | counted service ids |
| installation reach dependency | requirement identity string + counted service-id upper bound |

Semantic format marker 286 retains the structural qualification change table
after the structural domains. Each row is one explicit `value as +D` or
`value as -D` on a structural value: the successor edge and structural argument
ordinal that carry it, the source place, and the fresh destination block
parameter whose declared whole-value domains differ from the source's. Rows are
strictly ordered by machine, edge and ordinal; each row's establishments are
strictly ordered by domain and name only domains the change adds that have
issuer routes. Marker 286 combines these rows and complete callable contracts
with marker 276's numeric clauses, marker 273's public result-lifetime groups,
installation-bound service rows and optional machine-parameter upper bounds.
The combined format also retains typed integer float-equation operands, complete
saved domain access policies, exact subject/type/case/field declaration identities,
and the original template entry for specialized machines.
An absent machine upper bound differs from an explicit empty bound. Vocabulary
marker 142 describes this combined schema. The incompatible predecessor schemas
marked 280 through 285, including independent layouts that shared marker 280, and
every earlier semantic format reject before payload interpretation.
Version 117 of the `OMGFCV\0\0` fixed-view recovery envelope encoded this
semantic vocabulary. Version 119 binds each transferred claim's structural path
in the transformed instruction plan identity. Version 120 retains the domain and
route of each structural operation result qualification establishment in both the
recovery payload and the transformed instruction plan identity. It also preserves
record and sum requirements and the projected qualifications of target parameters.
The reader rejects earlier recovery envelopes at the header.

Semantic schema images use version 2. Declaration shape 4 describes an exact
compiler-owned scalar: its payload retains Boolean, integer sign and width,
address, or IEEE format identity. Address is target-parametric, not a fixed-width
integer. Primitive roots have no fields, cases, parameters or retired members;
their canonical builtin identity and semantic revision replace authored source
identity and revision. Other declaration shapes retain their source identities.
Version 1 images and inconsistent primitive payloads reject before use.

A present domain access policy carries the complete runtime schema image,
optional issuance callers, counted reader and writer rules, observations and
service reach. Each rule retains its exact schema region and optional structural
path. A caller retains its required flag, three description byte strings and
establishment route. An observation begins with a Boolean presence flag. A present
observation carries a one-byte family tag, the corresponding payload and a
one-byte exposure (0 for Exported, 1 for BindingPrivate).

| Tag | Family | Payload in order |
| --- | --- | --- |
| 0 | Stable | Boolean read, take, write, swap |
| 1 | External | One-byte read mode (0 None, 1 Read, 2 Take), Boolean write |
| 2 | Atomic | Boolean load, store, fetch_add, fetch_sub, fetch_xor, fetch_or, fetch_and, swap, compare_exchange, compare_exchange_once, try_exchange, try_exchange_once |

Reject unknown tags, read modes and exposures. Boolean fields accept only
0 and 1. These saved rules participate in the same canonical
domain encoding for artifact transport and downstream identity checks; receiving
cannot replace a missing rule or source identity with permission.

Storage declarations and identity-only referents share one type-id namespace.
Their ids and canonical identities are disjoint, and each roster is strictly
ordered by type id. Every identity-only row is the target of a reference
carrier. A pointer edge may name either roster; by-value fields, array elements,
owned storage and dereference projections require concrete declarations.
Naming a pointer target supplies no layout or access authority. The
foreign transport role is separate from a pointee body: `false` names one
native pointer, `true` names the target's two-word descriptor. The checked
producer retains this distinction without expanding the pointee. It supplies
neither owned storage nor field/dereference authority. This keeps
`Nest<T>` containing `@Nest<[T; 2]>` finite without truncating type identity or
manufacturing a placeholder shape. Zero array extent does not erase its element.

Structural type declarations are strictly ordered by structural type id; a
declaration's record and mixed fields are strictly ordered by structural field
id, its sum and mixed cases by structural case id, and each case's payload
fields by structural field id. Domains are strictly ordered by domain id.
Services are strictly ordered by service id with strictly ordered parents.
The concrete root service reach is strictly ordered, and installation reach
dependencies are strictly ordered by requirement identity with each upper
bound strictly ordered.

<!-- structural-type-shape-tags -->

| tag | Structural type shape | Fields after the tag |
| --- | --- | --- |
| 1 | Record | counted structural fields + counted requires propositions |
| 2 | FixedArray | element structural type id + `u8` extent (0 + `u64` length; 1 + scalar application id) |
| 3 | Sum | counted structural cases + counted requires propositions |
| 4 | ByteSequence | byte-sequence carrier |
| 5 | Mixed | counted structural fields + counted structural cases |
| 6 | PrimitiveScalar | scalar type + `bool` restriction presence (when true: structural field type restricting its values) |
| 7 | Reference | referent structural type id + structural access |
| 8 | ElementView | element structural type id + `bool` access presence + optional structural access |
| 9 | retired | former Fused-only carrier; reject |
| 10 | Record (authored storage) | `u64` byte size + `u64` byte alignment + counted structural fields + one [authored field storage](#authored-field-storage) per field + counted requires propositions |
| 11 | retired | former routed `Binding<R>` carrier; reject |
| 12 | retired | former refined PrimitiveScalar; reject (tag 6 carries optional restriction) |
| 13 | Record (target layout) | `u32` layout application + counted structural fields + counted requires propositions |
| 14 | Record (access view) | tag 10's fields |
| 15 | Record (accessor) | tag 10's fields |
| 16 | AtomicCell | structural field type; only `Atomic` and `AtomicBoundedInteger` are admitted |
| 17 | retired | former Record with requires; reject (tags 1, 10, 13, 14, and 15 carry requires unconditionally) |
| 18 | retired | former Sum with requires; reject (tag 3 carries requires unconditionally) |
| 19 | Opaque | — |
| 21 | BorrowingOpaque | Nonzero `u32` count of declared lifetime parameters. An owned occurrence retains the loans it receives from its producer; it exposes neither a reference field nor a concrete address. |
| 22 | Sum (target layout) | `u32` layout application + counted common structural fields + counted structural cases + counted requires propositions |
| 23 | retired | former TargetSum with requires; reject (tag 22 carries requires unconditionally) |
| 24 | Finite callable family | Nonempty counted runtime callable fields with packed storage. The family has no record predicates. Build checks that each descriptor selects the same uncaptured template. |

Tags 9, 11, 12, 17, 18, and 23 are retired: a decoder rejects them rather than
reinterpreting them. Checking rejects a boundary trait in every runtime value
position, so no structural declaration carries a supplied provider.

<a id="authored-field-storage"></a>

<!-- authored-field-storage-tags -->

| tag | Authored field storage | Fields after the tag |
| --- | --- | --- |
| 0 | None | — |
| 1 | Scalar | `u64` byte offset + `bool` stored-scalar presence + optional stored scalar type |
| 2 | retired | former Scalar with stored scalar type; reject (tag 1 carries optional stored scalar type) |
| 3 | Repeated | `u64` byte offset + `u64` element stride |
| 4 | Direct | `u64` byte offset |
| 6 | Fragmented | nonempty counted bit fragments of five `u64`s |

<!-- byte-sequence-carrier-tags -->

| tag | Byte-sequence carrier | Fields after the tag |
| --- | --- | --- |
| 1 | BorrowedView | optional structural access (`u8` 0 absent, else an access tag) |
| 2 | BoundedOwned | `u64` capacity |
| 3 | BoundedView | optional structural access + `u64` capacity |

<!-- binding-relevance-tags -->

| tag | Binding relevance |
| --- | --- |
| 1 | Relevant |
| 2 | Erased |

<!-- structural-field-type-tags -->

| tag | Structural field type | Fields after the tag |
| --- | --- | --- |
| 1 | Scalar | scalar type |
| 2 | Structural | structural type id |
| 3 | Erased | type identity index (`u32`) + `bool` scalar presence + optional scalar type |
| 4 | IeeeFloat | IEEE float format |
| 5 | ByteSequence | byte-sequence carrier + `u8` predicate-set bitmask (`0` unpredicated, nonzero `ByteSequencePredicateSet` bits) |
| 6 | BoundedInteger | integer type + integer value minimum + integer value maximum |
| 7 | retired | former PredicateByteSequence; reject (tag 5 carries predicate-set bitmask) |
| 8 | Atomic | scalar type; only Boolean, non-address 8-, 16-, 32-, and 64-bit integers, and unqualified `u128` are admitted. An atomic access to `u128` must be event 5 (decisive compare-exchange) |
| 9 | RefinedScalar | scalar type + proposition the value satisfies |
| 10 | AtomicBoundedInteger | integer type + integer value minimum + integer value maximum |
| 11 | retired | former Erased scalar; reject (tag 3 carries optional scalar type) |

<!-- structural-access-tags -->

| tag | Structural access |
| --- | --- |
| 1 | Owned |
| 2 | SharedBorrow |
| 3 | MutableBorrow |
| 4 | WriteOnlyBorrow |

<!-- structural-multiplicity-tags -->

| tag | Structural multiplicity |
| --- | --- |
| 1 | Unrestricted |
| 2 | Affine |
| 3 | Linear |

<!-- structural-path-segment-tags -->

| tag | Structural path segment | Fields after the tag |
| --- | --- | --- |
| 1 | Field | `u32` interned field identity |
| 2 | FixedIndex | `u64` index |
| 3 | Referent | none |
| 4 | FixedByteRange | `u64` start + `u64` end |
| 6 | RuntimeIndex | selector value id + obligation id |
| 7 | Case | case id |
| 8 | RepresentationView | structural type id + `bool` scalar-codec presence + optional scalar type |
| 10 | AllElements | none; qualification paths only |

`RuntimeIndex` selects one element of the fixed array its prefix resolves to
by the runtime integer the selector value holds. The operation carrying the
path owns the obligation; the verifier reconstructs `selector < extent` (and
`0 <= selector` for a signed carrier) from the declared extent, so no bound is
encoded. Tag 5 carried the retired parameter-position spelling with a restated
interval and is refused.

`FixedByteRange` retains the exact half-open byte window `[start, end)` of
initialized fixed-array backing for one borrowed call argument. Both endpoints
participate in canonical identity, including empty windows. This terminal
segment follows the backing's field-only path; it does not identify an owned
subtree or an escaping reference. The call's type, access, bounds, and overlap
checks remain required by [byte views](../../../../../../wiki/spec/terminal-psi/byte_views.md#calls-and-control-transfers).

<!-- canonical-path-segment-tags -->

| tag | Canonical structural path segment | Fields after the tag |
| --- | --- | --- |
| 1 | Field | structural field id |
| 2 | FixedIndex | `u64` index |
| 3 | Case | structural case id |
| 4 | Referent | — |

A canonical structural field path is a root place id + counted canonical path
segments. An IEEE float field path is a root place id + counted canonical
path segments.

<!-- content-projection-expression-tags -->

| tag | Content projection expression |
| --- | --- |
| 1 | IntervalSet | counted (start capacity scalar + end capacity scalar) bounds |
| 2 | Quantity | capacity scalar |

A capacity scalar inside a domain declaration is a [term table](#term-tables)
of rows, each a `u8` tag followed by its fields; `capacity scalar` below is an
operand handle:

<!-- content-projection-scalar-tags -->

| tag | Content projection scalar | Fields after the tag |
| --- | --- | --- |
| 1 | SubjectField | counted field path strings |
| 2 | RuntimeScalarEmbedding | counted field path strings |
| 3 | Natural | natural string |
| 4 | Successor | capacity scalar |
| 5 | Add | two capacity scalars |
| 6 | Subtract | two capacity scalars |
| 7 | Multiply | two capacity scalars |

### Access-view inputs and reborrow custody

Access-view inputs are strictly ordered by machine id, then runtime position;
a repeated `(machine, runtime position)` pair is a duplicate and rejects. The
reborrow rosters are positional: entries decode in producer-declared order and
are not re-sorted by the canonical-order checker. Every identity below is a
`u32` identity-table index.

| Row | Fields |
| --- | --- |
| access-view input | machine id + `u32` position + `u32` runtime position (index into the machine's structural parameters) + carrier identity + source machine identity + source state identity + source parameter identity + structural access + `bool` const binding + `bool` mutable binding + view identity + policy identity + policy-plan machine identity + schema identity + `u64` access-plan report fingerprint + 32-byte access-plan commitment |
| reborrow place | root identity string + counted place segments |
| reborrow restored call use | machine id + operation id + restoration class + call boundary + call target machine id + source machine identity string + source state identity string + direct root owner identity string + counted owner path segments + direct root place + activation boundary + weakening boundary + direct-root lifetime identity string + child owner identity string + counted owner path segments + child place + counted projection remainder segments + child access + child activation boundary + formation boundary + child weakening boundary + counted shared cohort |
| shared cohort member | child owner identity string + counted owner path segments + child place + child access + child activation boundary + child weakening boundary |

<!-- borrow-boundary-tags -->

| tag | Borrow boundary |
| --- | --- |
| 1 | Statement | `u64` statement index |
| 2 | Call | `u64` statement index + `u64` call ordinal + target identity string |

<!-- borrow-owner-segment-tags -->

| tag | Borrow owner path segment |
| --- | --- |
| 1 | Field | field name string |
| 2 | Case | case name string |
| 3 | FixedIndex | `u64` index |
| 4 | DynamicIndex |

<!-- borrow-place-segment-tags -->

| tag | Borrow place segment |
| --- | --- |
| 1 | Field | field name string |
| 2 | Case | case name string |
| 3 | FixedIndex | `u64` index |
| 4 | FixedRange | `u64` start + `u64` end |
| 5 | CapturedSelector | `u32` interned selector-formation identity |

<!-- restoration-class-tags -->

| tag | Reborrow restoration class |
| --- | --- |
| 1 | ExclusiveReactivation |
| 2 | SharedFreezeRestoration |

### Boundary machines and provider candidates

Marker 201 adds a counted module-level external-provider conformance roster
after boundary machines and before checked provider candidates. It is independent
of call shapes: directly lowered comparisons still require satisfaction evidence.
Each row contains the requirement's nominal declaration and callable identity
indices, optional requirement package digest, optional requirement schema,
optional four-byte numeric meaning,
optional authored target membership string, checked realization machine
declaration, optional realization package digest, optional selecting owner
(nominal declaration index, provider identity index, optional package digest),
and the structural external binding. Package digests are 32 bytes with a
presence Boolean; owners likewise have a presence Boolean. Binding tags retain
the language vocabulary: 2 = syscall followed by an i64 number, 3 = compiler
intrinsic with no payload (tags 4, 5, and 6 are retired and reject).
Rows are strictly ordered and unique. Referenced declarations and signatures
must exist; checked commitments and target membership must be
nonempty. Numeric meaning agrees with any corresponding callable boundary.
These are checked satisfaction edges, not provider choices or external execution
grants. Retained target applicability is exact declaration data, not a
same-path family lookup or a normalized overload's spelling.

Marker 204 adds counted structural arguments to each structural-case successor,
after its payload field ids and before its affine cleanup actions. These are
simultaneous bindings in the selected edge's ordinary source namespace, using
the same structural-argument encoding as other successors. The selected case,
payload fields and cleanup actions keep their existing meaning. Marker 204 also
retains all marker-203 fields; either earlier layout rejects.

Marker 203 adds the requirement-schema presence Boolean followed, when present,
by three identity-table indices: expected provider schema, method name, and
requirement owner. The existing overload and package fields remain authoritative;
these coordinates preserve the exact schema-method-row consistency checks without
reopening source or parsing rendered identities. Descriptor presence records an
eligible requirement shape, independently of whether its numeric meaning is
supported. Numeric meaning requires a descriptor; every descriptor index must
name nonempty text. A receiving selection still requires one exact method/row,
its original package owner, and supported meaning. Missing meaning never
selects an alternate execution path.

Marker 200 added optional numeric meaning immediately after the optional checked
callable: a presence Boolean followed, when
present, by four bytes. This meaning is independent of provider selection and
authority. Decoding checks the complete parameter/result signature, including
the structural IEEE classification result. Non-callable evidence cannot carry it.

| Kind | Byte 0 | Bytes 1–3 |
| --- | --- | --- |
| Named IEEE operation | 0 | operation tag, format, zero |
| Primitive IEEE binary | 1 | binary-operation tag, format, zero |
| Integer comparison | 2 | comparison tag, numeric type, zero |
| IEEE negation | 3 | format, zero, zero |
| Numeric conversion | 4 | source type, result type, arithmetic domain |

Formats are 0 = binary32, 1 = binary64. Numeric types are, in tag order:
i8, i16, i32, i64, u8, u16, u32, u64, f32, f64. Arithmetic domains are
0 = Exact, 1 = Wrapping, 2 = Saturating, 3 = Trapping; Wrapping conversions
and non-Exact conversions into floats are unsupported. Binary tags are
add, subtract, multiply, divide, equal, not-equal, less, less-or-equal, greater,
greater-or-equal; comparison tags are the last six in that order, starting at 0.
Named tags, starting at 0, are minimum, maximum, square_root,
multiply_then_add, fused_multiply_add, is_nan, is_finite, is_infinite, is_normal,
is_subnormal, classify, then add/subtract/multiply/divide/square_root/
fused_multiply_add, each with toward_zero, toward_positive, toward_negative in
that order. Unknown tags and nonzero padding reject. Changing this order
requires a format change; display spelling does not select a provider.

| Row | Fields |
| --- | --- |
| boundary machine | boundary machine id + identity string + declaring schema nominal identity + declaration-role tag + requirement-kind tag + completion tag + `bool` unconditional termination + optional attachment structural type id + counted parameter order + counted scalar parameter types + crash routes + counted structural parameters + result + optional declared result-lifetime groups + counted structural requirements + counted scalar requires propositions + counted scalar ensures propositions + counted program-local root introductions + counted content guarantees + fixed service reach + `bool` installation-bound service reach + optional owning service id + published service ceiling + published synchronous entries |
| optional structural type id | `u8` 0 absent; `u8` 1 + structural type id |
| structural requirement | `u32` argument index + domain id |
| program-local root introduction | `u32` argument index + `u32` source parameter position + qualification domain id + carrier structural type id + projection domain id + `u64` projection report fingerprint + content algebra + content projection expression + `u64` compatibility report identity |
| structural parameter | the machine-row structural parameter encoding |
| service reach | counted service ids |
| synchronous entries | counted service ids; strictly ordered |
| provider candidate | boundary machine id + requirement identity index + source requirement identity index + declaration application identity index + receiving application identity index + counted receiving region identity indices + provider identity index + selecting declaration nominal identity index + candidate identity index + source candidate identity index + optional source candidate package identity + candidate machine id + counted signature parameters + counted positional refinements + counted required domains + counted realized service-ceiling ids |
| optional source candidate package identity | `bool` present + 32-byte package digest when present |
| signature parameter | `u32` position + structural type id + structural multiplicity + structural access + counted qualification domain ids + counted projected qualifications |
| projected qualification | structural path + domain id |
| positional refinement | `u32` boundary parameter index + `u32` candidate parameter index |
| required domain | `u32` argument index + domain id |

Declaration-role tags are `0` for Callable and `1` for ContractEvidence.
Unknown tags reject. ContractEvidence retains proof-only foreign loan custody;
it cannot be invoked, installed, imported, or selected as a callable provider.
Its schema owner introduces no runtime provider demand. Callable signatures
retain their exact declaring schema owner; provider candidates retain their
exact selecting declaration independently of display labels and callable bodies.

Marker 253 retains the declaration application immediately before the receiving
application in both provider candidates and required provider instances. A
required instance encodes requirement identity, candidate identity, declaration
application, receiving application and counted receiving region identities.
The declaration application uses the selecting declaration's own public binders;
the receiving application retains the complete checked substitution at its use.
Selection compares the former with the selected schema, while installation keeps
both applications and the exact region tuple. Neither identity is an erased
runtime carrier, and one cannot replace the other. Older markers reject.

The receiving application retains the complete checked trait application, not
its erased runtime carrier. Receiving region identities follow the selecting
declaration's public binder order, including repeated and unused positions.
Zero receiving application means no closed trait application; it is never a
wildcard and requires a zero declaration application and an empty region tuple.
Nonzero declaration, receiving and region indices name
nonempty entries in this artifact's identity table. Only trait requirements may
carry this association. Installation preserves it beneath the exact admitted
candidate and artifact; retaining these bytes grants no selection, loan or
permission authority and does not itself open regional provider eligibility.

Boundary completion tags are `0` for the exact normal-return provider premise
and `1` for external process exit. Unknown tags reject. Completion is independent
of the result and reach rosters and must match the exact admitted provider
contract. The transitional external Unit encoding remains unsupported in
implicit cleanup and does not supply an external terminal invocation or trace.

The unconditional termination bit retains an explicit `Terminates` contract
with no progress premises. Normal completion alone does not promise finite
work. Conditional termination projects to false; its premises remain in the
provider schema and cannot be discharged by this bit. Native admission compares
the bit with that exact schema. Checked provider bodies and executable cleanup
dependencies must independently preserve finite normal completion, including
ranked control cycles and the contracts of opaque calls.

<!-- boundary-parameter-kind-tags -->

| tag | Boundary parameter kind |
| --- | --- |
| 0 | Scalar |
| 1 | Structural |

<!-- boundary-result-tags -->

| tag | Boundary machine result |
| --- | --- |
| 0 | Unit |
| 1 | Scalar | scalar type |
| 2 | Structural | structural type id + structural multiplicity + counted qualification domain ids + counted projected qualifications |

<!-- boundary-content-guarantee-tags -->

| tag | Boundary content guarantee |
| --- | --- |
| 1 | Conservation | content conservation guarantee |
| 2 | RetainedBorrow | retained-borrow custody |

A content conservation guarantee is a `u64` report fingerprint + counted
structural places (each a place id + content structural place kind) + a
content conservation (content algebra + content term + content term).

| Row | Fields |
| --- | --- |
| retained-borrow custody | callable identity string + source retained-borrow place + result retained-borrow place + structural access + `u32` callable lifetime parameter count + `u32` callable lifetime parameter ordinal + result nominal identity string + result structural multiplicity + `u32` result lifetime argument count + `u32` result lifetime argument ordinal + `bool` result lifetime slot erased + retained semantic domain id + source retained-borrow projection + result retained-borrow projection |
| retained-borrow place | content place version + retained-borrow root + counted retained-borrow segments |
| retained-borrow projection | semantic domain id + carrier identity string + domain id + `u64` report fingerprint + content algebra + content projection expression |

<!-- retained-borrow-root-tags -->

| tag | Retained-borrow root |
| --- | --- |
| 1 | Parameter | `u32` position + identity string |
| 2 | Result |

<!-- retained-borrow-segment-tags -->

| tag | Retained-borrow place segment |
| --- | --- |
| 1 | Case | case name string |
| 2 | Field | field name string |
| 3 | FixedIndex | `u64` index |

Retained-borrow place segments order Case before Field — deliberately the
reverse of the content-place segment table; the two tag spaces are
independent and a receiver must not share the decode table.

Boundary machines are strictly ordered by boundary machine id with canonical
crash routes, dense parameter positions, strictly ordered requirements,
canonical strictly increasing scalar requires propositions (the machine
contract `requires` rule) and strictly ordered service ceilings. Provider candidates are strictly ordered
by boundary machine id, then provider identity, then selecting declaration, then candidate identity, then
candidate machine id.

Machine proof contracts and boundary declarations encode separate counted
lists for entry and normal-return domain memberships. An entry row names one
formal or a projection of it. A normal-return row names the result, a formal,
or a projection of either. Both lists use the same row encoding: a scalar term and
scalar domain, or a structural root, canonical path, content version and
structural domain. Each list is strictly increasing. The declared types and
overload keys stay the same. Predicates remain ordinary requirements or
guarantees, and checked bodies must establish the promised facts after cleanup.

Each service method encodes its membership list in public parameter order,
followed by result memberships and then normal-return input memberships. A row
starts with a one-byte subject tag. Tag `1` selects the normal result. Tags `2`
and `3` select an input on entry and on normal return, respectively. Both input
tags carry a little-endian `u32` ordinal. Next come the counted path and the canonical domain application
identity. Field and case steps retain named or numbered member identities;
fixed indices retain their exact integer. Receivers validate the input ordinal
or result presence against the signature. Native checks compare the complete
roster with the selected service method, including the phase and projection.

### Resolved storage paths in callable invocation summaries

Each step starts with a one-byte tag. A fixed array window retains its bounds
so a reader can locate a field relative to the start of that window.

| Tag | Step | Payload |
| --- | --- | --- |
| 0 | Field | field id |
| 1 | Case | case id |
| 2 | FixedIndex | u64 element index |
| 3 | RuntimeIndex | selector value id |
| 4 | Extent | empty |
| 5 | RepresentationView | structural type id and optional stored scalar |
| 6 | Referent | empty |
| 7 | AnyElement | empty |
| 9 | FixedRange | u64 start (inclusive) and u64 end (exclusive), in elements |

Tag 8 is unassigned. Unknown generic contents have no executable path encoding.

### Runtime callable contracts and selections

A stored machine value names an exact code selection under a complete callable
contract. Scalar tag 4 retains that contract independently of the chosen body.
Operation 138 constructs the descriptor value; operation 139 invokes the value
it receives. Neither operation uses the legacy implementation-table roster to
choose a signature or replace the current value with a named body.

The callable catalog immediately follows `provider_instance_requirements`.
It contains five counted tables, in order: contracts, descriptors, optional
named-machine envelopes, optional boundary envelopes, and declaration envelopes. Each sparse envelope
table is indexed by its machine or boundary id minus one; a present row repeats
that exact id. These rows retain complete checked declaration ceilings
independently of a descriptor's refinement assertion.

| Row | Fields, in wire order |
| --- | --- |
| callable contract | contract id + normalized contract identity-table index + optional requirement identity-table index + scalar parameter declarations + runtime parameter-order tags + structural parameter declarations + boundary result shape + machine proof-result declaration + entry claim paths + result claim paths + machine proof contract + evidence lanes + operational envelope |
| callable evidence lane | evidence-lane kind + `u32` position + proof declaration + proof application + evidence term + argument subjects |
| machine descriptor | descriptor id + contract id + machine id + origin + refinement obligation ids + ordinary obligation proof evidence records |
| descriptor origin | application identity-table index + optional conformance identity-table index + optional requirement identity-table index |
| named-machine envelope | machine id + operational envelope |
| boundary envelope | boundary machine id + operational envelope |
| declaration envelope | public contract id + operational envelope |
| operational envelope | service ids + invocation dependencies + suspension Boolean + blocking Boolean + termination guarantee |
| termination premise | `u32` parameter position + structural path + domain id |

Declaration envelopes are strictly ordered by public contract id. Each retained
public declaration contract has exactly one complete row, including callable
parameter invocation dependencies and termination premises. A selected call
reads that public row independently of its chosen implementation. Missing,
duplicate or unrelated rows reject.

Lists use ordinary counted-table encoding. Optional identity-table indices use a
presence Boolean followed by a `u32` index; both envelope tables likewise
use a presence Boolean before each present row. The existing declaration,
result, claim, proof and proof evidence encodings apply to the corresponding fields.
Runtime parameter-order tags are `0` scalar and `1` structural; erased formals
have no runtime position. An invocation dependency is tag `1` plus a `u32`
callable parameter position, tag `2` plus a service id, or tag `3` plus a
projected callable parameter (`u32` parameter position + static field path). Termination tag `0`
provides no guarantee; tag `1` is followed by counted termination premises.
Other tags reject.

Receiving checks each opaque scalar's contract association and each descriptor's
exact selected machine, origin and refinement evidence. The complete evidence
lane roster belongs to the contract; a missing or substituted lane cannot be
recovered by choosing a representative implementation. Callable values have no
integer, equality or proof-term interpretation. The catalog supplies no package
opening or independently replaceable component authority.

### Float-meaning rows

| Row | Fields |
| --- | --- |
| float-meaning projection | `u32` proof value id + proof-only value type + float-meaning source + projection operation + projection contract |
| projection contract | `u16` float format + `u8` operation + `u8` declaration + `u16` catalog version + 32-byte commitment |
| float semantic contract identity | semantic operation identity + `u16` catalog version + 32-byte commitment |
| float-meaning equality | `u32` proposition id + `u32` left proof value + `u32` right proof value |
| IEEE float field | root place id + counted canonical path segments |

A semantic operation identity starts with a `u8` tag: `0` carries the fixed
catalog row as `u8`; `1`, `2` and `3` carry FromInteger, ToIntegerExact and
ToIntegerSaturating, respectively, followed by a `u8` sign (`0` unsigned,
`1` signed) and positive `u64` width. Receiving rejoins the complete identity
to the catalog; a matching name alone does not establish the contract.

<!-- float-value-type-tags -->

| tag | Proof-only value type |
| --- | --- |
| 1 | FloatMeaning |

<!-- float-meaning-source-tags -->

| tag | Float-meaning source |
| --- | --- |
| 1 | retired | former TransitionalInput; rejected |
| 2 | ExactBinary32Literal | `u32` bit pattern |
| 3 | ExactBinary64Literal | `u64` bit pattern |
| 4 | DirectMachineParameter | owner machine id + parameter value id + IEEE float format |
| 5 | DirectMachineResult | owner machine id + result id + IEEE float format |
| 6 | DirectOperationResult | owner machine id + producer operation id + result id + IEEE float format |
| 7 | DirectBlockParameter | owner machine id + block id + block parameter id + IEEE float format |
| 8 | DirectCallResult | owner machine id + producer operation id + call result id + IEEE float format |
| 9 | DirectStructuralLeaf | owner machine id + IEEE float field + IEEE float format |
| 10 | SemanticApplication | float semantic contract identity + IEEE float format + counted operands |

<!-- ieee-format-tags -->

| tag | IEEE float format |
| --- | --- |
| 1 | Binary32 |
| 2 | Binary64 |

<!-- float-operand-tags -->

| tag | Float semantic operand |
| --- | --- |
| 1 | Format | IEEE float format |
| 2 | Meaning | `u32` proof value id |

<!-- float-projection-operation-tags -->

| tag | Float-meaning projection operation |
| --- | --- |
| 1 | Meaning32 |
| 2 | Meaning64 |

Projection rows carry dense proof value ids equal to their table position.
Equality rows carry dense proposition ids equal to their position and
ordered operands. A projection source's IEEE float format is redundant with
the referenced semantic contract row and is checked against it.

### Proposition and evidence declarations

| Row | Fields |
| --- | --- |
| proposition declaration | proposition id + proposition name string + counted binders + counted parameter type strings + proposition evidence |
| proposition binder | binder name string + binder kind |
| proposition application | proposition id + declaration id + counted binder arguments + counted argument strings + optional evidence interface |
| binder argument | binder argument kind + `u8` selector (0 + identity string; 1 + evidence projection) |
| evidence projection | evidence term id + declaring trait identity string + counted declaring trait argument strings + requirement identity string |
| evidence interface | trait identity string + counted argument strings + counted requirements |
| evidence interface requirement | declaring trait identity string + counted declaring trait argument strings + requirement identity string |
| evidence term | evidence term id + proposition id + evidence interface |
| evidence contract lane | machine id + lane kind + `u32` position + evidence term id + optional output field string + counted typed argument subjects |
| evidence argument subject | `u8` tag + `u32` proposition argument position + tag-specific fields |

Every declaration argument has one positional subject row. Parameter subjects
name either a scalar-formal position or a structural-formal position with its
exact physical projection. These rows express declaration substitution; they
introduce no executable observation, read permission, or storage. Runtime
consumption joins them with evaluated operands and current snapshot history.
Application display strings do not establish runtime value equality. An unknown
subject remains explicitly unavailable to that consumption.

| tag | Evidence argument subject | Fields after argument position |
| --- | --- | --- |
| 1 | Parameter | `u32` formal position + optional structural path |
| 2 | Result | — |
| 3 | Closed | — |
| 4 | Unknown | — |

<!-- proposition-binder-kind-tags -->

| tag | Proposition binder kind |
| --- | --- |
| 1 | Type |
| 2 | Const | type identity string |
| 3 | Machine |

<!-- proposition-evidence-tags -->

| tag | Proposition evidence |
| --- | --- |
| 1 | FactOnly |
| 2 | Witness | evidence type identity string |

<!-- binder-argument-kind-tags -->

| tag | Binder argument kind |
| --- | --- |
| 1 | Type |
| 2 | Const |
| 3 | Machine |

<!-- proposition-binder-argument-tags -->

| tag | Binder argument selector | Fields after the tag |
| --- | --- | --- |
| 0 | Identity | identity string |
| 1 | EvidenceProjection | evidence projection |

<!-- proposition-evidence-interface-tags -->

| tag | Evidence interface selector | Fields after the tag |
| --- | --- | --- |
| 0 | Absent | — |
| 1 | Present | evidence interface |

<!-- evidence-lane-kind-tags -->

| tag | Evidence contract lane kind |
| --- | --- |
| 1 | Requires |
| 2 | Ensures |

Proposition declarations and applications are strictly ordered by semantic
identity and by proposition id; application and evidence-interface selectors
encode each argument's provenance (0 source identity string, 1 evidence
projection). Evidence terms are strictly ordered by proposition id,
interface, and term id and separately by term id; lanes are strictly ordered
by machine id, lane kind, and position.

### Proof-output invocations and recursive components

| Row | Fields |
| --- | --- |
| proof-output invocation | caller machine id + `u32` ordinal + target machine identity string + optional static requirement dispatch + optional runtime result + optional runtime call + counted evidence arguments + counted outputs |
| static requirement dispatch | `u64` conformance application report fingerprint + 32-byte commitment + public requirement identity + declaring trait identity + requirement identity + realization identity + realization callable identity + realization machine id |
| runtime result | `u8` presence; when present `u8` role (0 Unit; 1 + scalar type; 2 NoNormal) |
| runtime call | `u8` presence; when present tagged invocation site (as above) + callee machine id |
| evidence argument | `u32` input position + callee proposition id + source evidence term id + instantiated proposition id |
| output | `u32` output position + output field string + callee proposition id + optional callee output evidence term id + instantiated proposition id + optional `u32` forwarded input position + optional evidence term id |
| proof recursive component | ranking relation + rank type identity string + counted member types + counted members + counted edges |
| member type | type identity string + counted fields (each field identity string + type identity string) |
| recursive component member | contract id + machine identity string + rank parameter identity string |
| recursive component edge | caller contract id + callee contract id + call site + counted strict member path strings |

Optional fields above are a `u8` 0/1 presence flag followed by the payload
when present. Proof-output invocations are strictly ordered by caller machine
id and ordinal, and each call's outputs are positional by output position.

<!-- ranking-relation-tags -->

| tag | Proof ranking relation |
| --- | --- |
| 1 | StructuralSubterm |
| 2 | StructuralSubtermCycles |

`StructuralSubterm` requires a nonempty structural member path on every edge.
`StructuralSubtermCycles` also permits an empty path, meaning the exact ranked
value is preserved. Its rank-preserving edges must form an acyclic graph;
every complete recursive cycle therefore contains a strict structural descent.
Both forms require every exact internal call occurrence and one common rank type.

<!-- recursive-call-site-tags -->

| tag | Recursive proof call site |
| --- | --- |
| 1 | Statement | state identity string + `u64` statement index |
| 2 | Expression | state identity string + `u64` statement index + `u64` expression ordinal |
| 3 | Transition | state identity string + `u64` statement index + transition lane |

<!-- recursive-transition-lane-tags -->

| tag | Recursive transition lane |
| --- | --- |
| 1 | Target |
| 2 | Continuation |

### Logical theorem parameters

A logical parameter retains the full implication its caller supplies, rather
than an executable callback. Each table below is counted; its keys are strictly
increasing. Parameter keys are `(machine, proof position)`, application keys are
`(machine, edge)`, and supply keys are `(machine, invocation site, proof position)`.
The proof position indexes the owning machine's erased proof formals.
An application's proof source is either that position or a named machine. A
named machine does no work: it returns nothing, has one block with no
operations that returns, no structural parameters, erased proof formals,
crash routes, reach, suspension or blocking. Its subjects
are its scalar formals and then its erased scalar formals, numbered from one,
and its implication is its `requires` and `ensures`.

| Row | Fields |
| --- | --- |
| theorem contract | theorem hypothesis + counted theorem hypotheses |
| theorem hypothesis | counted scalar formal declarations + counted theorem sum subjects + counted requires propositions + counted ensures propositions |
| theorem sum subject | place id + structural type id |
| theorem parameter | owner machine id + `u32` proof position + theorem contract |
| theorem application | owner machine id + edge id + successor block id + proof source + counted fixed scalar subjects + counted sum argument place ids + counted premise obligation ids + counted theorem instantiations |
| theorem supply | caller machine id + invocation site + `u32` proof position + proof source + counted proof evidence envelopes + counted theorem instantiations |
| theorem instantiation | proof source + counted proof evidence envelopes |
| proof source | `u8`: 1 + cited machine id; 2 + `u32` caller proof-formal position |

An application supplies every substituted premise on its edge. Only its unique
ordinary successor may use the conclusions. The recorded subjects are captured
scalar values or literals; this metadata grants no storage access or runtime
call. The [logical-hypothesis rule](../../../../../../wiki/spec/proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use)
requires the whole implication over arbitrary admitted subjects, even when a
particular caller supplies a constant.

A named supply retains three checked derivations in order: the cited contract's
implication, the alias premises implying the cited premises, and the alias
premises plus cited conclusions implying the alias conclusions. The source checker
composes these derivations into the complete Strict proof and checks its
mathematical type. Ordinary decoding checks each recorded judgment’s source,
role and subjects, its invocation, and the actual proof evidence’s canonical
encoding and declared type. Source-bound validation can replay the derivations.
The receiving host authorizes the exact artifact and its assumption dependencies
under [publication and separate consumption](../../../../../../wiki/spec/terminal-psi/product.md#publication-and-separate-consumption). A forwarded supply names the caller's exact
proof formal, carries no new derivation, and must have the same complete type.
The selected theorem remains derivation provenance; it does not select runtime
code or determine Strict proof identity.

A named supply whose machine declares proof formals of its own carries one
instantiation for each, in that machine's header order, and only such a supply
carries any. Its cited implication is still derived from its contract alone.
Each instantiation answers the cited machine's own formal at that position: a
named one retains the same three derivations against that formal's contract,
and a forwarded one names the caller's exact proof formal, carries no
derivation and must have the same complete type as the cited machine's formal.
An instantiation cannot itself be instantiated or name the cited machine.

A theorem contract's hypotheses are its own proof parameters, in its header
order; each is a contract with none of its own. Its complete type binds them
after its subjects and before its premises:
`Π subjects. Π hypotheses. Π premises. conclusion`. Each hypothesis's type
arrives with the declarations it names, appended after the subjects', so the
same contract always has the same type. A supply for such a parameter names a
machine whose own proof formals have exactly those contracts, in order, and
carries no instantiation; its derivations are unchanged. An application of such
a parameter carries one instantiation for each hypothesis, checked as a
supply's instantiation is against that hypothesis. Every other application
carries none.

A theorem sum subject names one sum input of the contract. Its places number
the contract's sum subjects from 1, in order, and its clauses name it by that
place: a case test as structural case membership, and a payload read as a
structural read under that case's field path. A record input is still its
scalar leaves among the formal declarations. The checker refuses a contract
with a sum subject until its kernel type is defined.

### Closed conformance applications

Conformance identity is the named implementation, its complete telescope and
trait application, realization callables, schemas, static applications, rows,
laws, and callable identities (legacy `optional subject identity` is removed).

| Row | Fields |
| --- | --- |
| closed conformance application | owner machine id + `u32` declaration identity-table index + counted telescope bindings + `u32` trait identity-table index + counted trait lifetime argument strings + counted trait argument strings + counted realization callables + counted schemas + counted static applications + counted conformance rows + `u64` report fingerprint + 32-byte commitment |
| telescope binding | parameter string + parameter kind + argument string |
| realization callable | `u32` source callable identity-table index + callable + callable result |
| conformance row | requirement declaration nominal + `u32` declaring trait identity-table index + `u32` public requirement identity-table index + counted `u32` family tuple identity indices + `u32` requirement identity-table index + `u32` realization identity-table index + optional `u32` realization callable identity-table index |

From marker 273, the public header's machine contract (not the static method
application) retains an optional list of declared result lifetime groups.
Each group contains counted input lifetime
dependencies (the existing referent/stored dependency encoding), followed by
counted structural result paths. One group shares its complete input set among
its result paths; the encoding does not expand an input-by-result matrix.
An absent list means that the instantiated frontier remains unavailable. A
present empty list declares no borrowed result. An empty input set within a
group denotes a caller-chosen result lifetime and supplies no backing authority.

The original requirement definition uses domain `omega.requirement-schema.v4`.
After its existing signature and telescope it retains a type-presence byte.
When present, a counted outer lifetime roster, counted complete parameter type
identities and one complete result type identity follow. The type identities
bind declared lifetimes to canonical `schema` ordinals; an absent type section
cannot authorize a selected borrowed result. The receiver derives the input
union from this original type relation and requires the public header's groups
to agree. Constraint
and array-length type arguments do not become stored reference occurrences.
Unresolved nominal or method-argument frontiers remain unavailable.

Within a result's returned-reference alternatives, source tag 1 names an
ordinary parameter and tag 2 names invocation backing. Tag 3 names a parameter
whose shared input was reborrowed through a checked mutability upgrade. It
stores the parameter place, shared input access, extent and projection using
the same fields as tag 1. Its effective result access is mutable. The checker
validates this origin against the returned value's actual formation.

These groups come from the original public signature and its complete method
tuple before lifetime erasure. No commitment replaces that independent
declaration check. The implementing body's actual return origins remain separate:
receiving checks must not replace the public input set with those narrower
origins. Backing formation, access, source correspondence and loan completion
remain independent obligations; retaining a group does not establish them.

<!-- conformance-parameter-kind-tags -->

| tag | Conformance parameter kind |
| --- | --- |
| 1 | Lifetime |
| 2 | Type |
| 3 | Const |
| 4 | Machine |

<!-- callable-result-tags -->

| tag | Callable result |
| --- | --- |
| 1 | Unit |
| 2 | Scalar (`ScalarType` payload) |
| 3 | Structural (`StructuralTypeId` payload) |

Closed conformance applications are strictly ordered by owner machine id,
declaration identity, and report fingerprint.

### Suspension rows

The suspension section is a bare `u32` call-plan count, then counted call
sites, then counted call plans.

| Row | Fields |
| --- | --- |
| suspension call site | operation id + crossing id + suspension call target + 32-byte frontier commitment |
| suspension call plan | operation id + crossing id + suspension call target + `u32` live value count + counted live values + loan graph |
| suspension live value | suspension place + suspension value type + suspension storage + `u32` claim count + counted claim ids + value-loan tag and optional link span |

<!-- suspension-target-tags -->

| tag | Suspension call target |
| --- | --- |
| 1 | Machine | machine id |
| 2 | Boundary | boundary machine id |
| 5 | retired | former Dynamic; rejected |
| 6 | Callable | callee value id + callable contract id |

<!-- suspension-place-tags -->

| tag | Suspension place |
| --- | --- |
| 1 | Scalar | value id |
| 2 | Structural | place id + structural access + counted structural path segments |

<!-- suspension-value-type-tags -->

| tag | Suspension value type |
| --- | --- |
| 1 | Scalar | scalar type |
| 2 | Structural | structural type id |

<!-- suspension-storage-tags -->

| tag | Suspension storage |
| --- | --- |
| 2 | Parameter |
| 3 | Local |
| 4 | CallArgument |

Suspension call sites and plans are strictly ordered by operation id and
crossing id; each plan's live values are nondecreasing by place, storage and
value type. These are demand occurrences, not unique storage
identities: two actual positions may name the same storage and still contribute
separate rows and claims. Preserve every occurrence and the complete
count; do not deduplicate equal coordinates. Each live value's claims are
strictly ordered by claim id. The frontier commitment uses the
`terminal-suspension-frontier-v9` domain and includes the ordered roster and
its cardinality, each value's loan links and the complete loan graph. Marker
137 adds evaluated-actual captures; earlier markers are not reinterpreted.

Each live value ends with a loan tag: `0` unresolved, `1` view-free, or `2`
followed by a span into the plan's loan-link arena. The plan then encodes counted
structural path segments, counted value-to-loan handles, counted supplier
handles and counted loan occurrences. Marker 158 replaces a single supplier
handle with a span of immediate supplier alternatives; earlier markers are not
reinterpreted. Shared predecessors retain custody without enumerating histories.
Handles are `u32` one-based slot plus `u32` generation: zero/zero is absent,
and resident slots use generation 1. Spans add a `u32` count and retain the
zero/zero/zero empty representation. Decoder bounds checks concern foreign
coordinates, not source borrow admission.

A loan occurrence encodes capture, backing, resource kind, parent handle,
supplier span, structural access and an active-at-call Boolean. Capture is
`0` unresolved, or `1` followed by formation operation, carrier place, source
place, source access and a source-path span, or `2` followed by a `u32`
retained live-value position and a captured-leaf path span. This position
must name a structural Parameter or CallArgument occurrence. Its path selects the already
evaluated descriptor, not a source expression to evaluate again. Backing is
`0` unresolved,
`1` plus a `u32` retained-owner live-value position, or `2` plus an incoming
structural argument. Resource kind is `0` unresolved, `1` direct root,
`2` reborrow, or `3` invocation-entry reference permission. Marker 197 combines
ingress captures, ordinary no-normal invocations and inherited scalar-domain
membership rows. Earlier independent marker-195 and marker-196 layouts reject
rather than being reinterpreted.
Parentage and supplier transport are distinct relationships.
Incoming referents are not descriptor-slot ownership; retired dependencies do
not become active because descendants retain them. These rows record demands,
not a completed lifetime, activation or physical-preservation judgment.

### Operation crash contracts

| Row | Fields |
| --- | --- |
| operation crash contract | machine id + operation id + published crash routes + crash continuations |
| crash routes / continuations | counted crash route buckets |
| crash route bucket | crash cause + counted alternatives |

<!-- crash-cause-tags -->

| tag | Crash cause |
| --- | --- |
| 1 | Trap |
| 2 | Abort |

<!-- crash-route-guard-tags -->

| tag | Crash route guard |
| --- | --- |
| 0 | Truth |
| 1 | Predicate | proposition |

Crash route buckets are strictly ordered by crash cause; each bucket's
alternatives are nonempty and strictly increasing, with Truth permitted only
as the sole alternative. Predicate alternatives must be canonical
propositions. An operation's published crash routes must be nonempty.
Operation crash contracts are strictly ordered by machine id and operation
id.

## Canonical artifact

The transport envelope starts with `PSIART\0\0` and a `u16` format marker.
Only marker 5 is valid. Readers reject any other marker (including legacy marker 4) before reading lengths.

<!-- artifact-framing -->
| # | Framing field | Bytes |
| --- | --- | --- |
| 1 | semantic section length | `u64` byte length of the semantic module section |
| 2 | optimization section length | `u64` byte length of the optimization execution section |
| 3 | debug presence | `u8`: 0 absent; 1 + `u64` debug section byte length |
| 4 | publication section length | `u64` byte length, zero when publication is absent |
| 5 | named mathematical exports section length | `u64` byte length, zero when named mathematical exports are absent |
| 6 | section bytes | Semantic, optimization, debug (when present), publication (when present), then named mathematical exports (when present) |

The publication section starts with a `u64` byte length followed by that many
bytes of record-storage encoded `PublishedEntryMetadata`. Within that record,
sequence and string lengths use unsigned LEB128. The outer section length
and metadata byte length remain fixed-width `u64` fields. The record holds machine
provenance, whether the program has bound applications, custody for entry and
calling declarations, calling relationship locations, target-scoped
`ExportedDataObject` records (with evaluated `CLayout`/`LayoutStorage` bytes and
`PrivateCallbackSlot` machine relocations), and target-scoped `ExportedMachine`
records (with a target string, the complete Build declaration path and the
resolved `MachineId`), serialized unconditionally in that order, followed by an
optional trailing sequence of target-scoped `PublishedTargetCpuFeatures` records
(target string, architecture tag `1` for x86-64 or `2` for AArch64, guaranteed
feature bitmask `u32`, disabled feature bitmask `u32`, sorted strictly ascending
by target and omitted when empty so canonical bytes are unique). Each list is
sorted by target and path; each key denotes one object or one checked machine.
Any bytes remaining in the section form one complete `PSIOEVD\0` operation-evidence
record for the same semantic module. Ending the section immediately after the
metadata encodes absent evidence. The receiver checks the declarations against
the module and validates the evidence seals when present. Each provenance
name and both endpoints of each caller row must identify a machine in the
module's executable machine table or its retained unoptimized behavior table.

Machine provenance begins with a little-endian `u16` layout word in
`128..=135`. This two-byte prefix cannot be a canonical sequence count.
Bits 0–1 select a uniform little-endian ID width (1, 2, 4 or 8 bytes).
Use the smallest width covering every machine ID in the names and caller
tables, including implicit IDs and both ends of links. Empty tables use
width 1. Bit 2 is set exactly when the name IDs are not `1..=count` in order.

1. Write a sequence of names. Each row has an explicit ID only when bit 2
   is set, then its string and optional source span in record-storage form.
2. Write a sequence of (callee, caller) ID pairs. Both IDs are always explicit;
   a retained machine need not have a name.

IDs are nonzero. Name IDs and callee IDs must each increase strictly. Reject
self-links, invalid descriptors, unnecessary width or explicit dense IDs.
Allocation charges use the expanded rows, not their stored widths.

The receiver validates the semantic module, rebinds the optimization and debug
sections to it, and reconstructs the artifact manifest. It rejects unknown
markers and debug tags, truncated sections, trailing bytes and sections that
do not re-encode to the exact transported bytes. The base manifest identity
bytes are `u16`
manifest format marker 4 + the `u16` vocabulary marker + the 32-byte program
fingerprint + the 32-byte optimization execution identity + the installation
and then the debug section fingerprints, each `u8` 0 absent or 1 + 32 bytes.
The base identity hashes those bytes under `psi-terminal-artifact-manifest\0`.
For a published artifact, hash the entire publication section under
`psi-publication-section\0`, then hash the 32-byte base identity followed by
the 32-byte publication fingerprint under `psi-published-artifact\0`. When the
optional named mathematical exports section is present, hash the entire
`PSIMEX\0\0` section under `psi-named-mathematical-exports-section\0`, then
hash the preceding 32-byte identity (base or published) followed by the
32-byte exports fingerprint under `psi-mathematical-exports-artifact\0`. Each
domain digest includes the `u64` byte length followed by the bytes being hashed.

### Named mathematical exports

An optional named mathematical exports section is `PSIMEX\0\0` + `u16` format
marker 1 + the shared `PSICORE\0` term table (`u32` node count + postorder DAG
node rows) + the shared `PSICORE\0` declaration signature (counted declaration
rows) + counted explicit assumptions + counted exported roots. When no
`Build::export_mathematics` selections exist, the section is omitted
(zero length in the `PSIART\0\0` header). The section sits before optional
trailing Section 6 `PSIALN\0\0` so `--omit-proof-certificates` preserves it
intact while stripping Section 6.

Each assumption row encodes its `u32` declaration index into the shared
signature followed by a tagged trust identity:

<!-- mathematical-export-assumption-tags -->
| Tag | Assumption identity | Fields after the tag |
| --- | --- | --- |
| 1 | Declared | `bool` has package identity + optional 32-byte package identity + module path string + canonical name string + 32-byte source content digest |
| 2 | QuotientScheme | `u8` quotient-scheme assumption tag |

<!-- quotient-scheme-assumption-tags -->
| Tag | Quotient-scheme assumption |
| --- | --- |
| 1 | Quotient |
| 2 | Project |
| 3 | Set |
| 4 | Sound |
| 5 | Effective |
| 6 | Elim |
| 7 | Beta |

Assumption rows are strictly increasing by `declaration_index`, and each named
declaration must be opaque (`body` absent). Exported roots must be nonempty and
strictly increasing by `(package_identity, module_path, canonical_name)`. Each
root encodes `bool` has package identity + optional 32-byte package identity +
module path string + canonical name string + 32-byte source content digest +
`u32` `declaration_index` (must name a transparent declaration in the shared
signature) + counted strictly increasing `u32` indices into the assumptions
table. Structural decoding checks canonical re-encoding without running the
proof kernel.

### Modular proof ledger

Format 346 permits one optional trailing Section 6 after the last declared
section of a marker 5 artifact. The six packed semantic tables, program
fingerprint, manifest and execution authority are unchanged. By default
`--emit-psi` includes the ledger. With `--omit-proof-certificates`, the file
ends exactly at the last declared section, with no padding, sentinel or
empty ledger. Inspection and interpretation allow that boundary. A proof
verifier must reject a saved artifact missing Section 6, and a reuse reader
must return no candidates. A compiler with source reruns the checker.
Any nonempty suffix must decode as one complete ledger and pass its
commitment check. A malformed suffix invalidates the envelope.

All integers are little endian. The 146-byte fixed header contains `PSIALN\0\0`,
revision `u32` 4, a `u32` machine count, the 32-byte compiler binary identity
(at `+16`), 32-byte declarations digest (at `+48`), 32-byte source digest (at `+80`;
zero for ordinary modular proof reuse, domain-separated live source digest for
shipped stdlib artifacts), `u16` vocabulary marker (at `+112`), and
32-byte module semantic fingerprint (at `+114`). Readers reject revision 3 or earlier.

The ABI key covers the header, contract and write frame. Content covers one isolated
machine. The nominal identity hash binds the machine's nominal declaration and state
identity for cross-program stdlib proof-candidate lookup. The declaration key includes
the proof policy. For these lookup keys only, local machine names use dense identity
slots, nominal selection commitments use 32 bytes of `0x01` and source-package owners
in local callable headers use first-occurrence ordinals. This removes file-wide
provenance from the proof comparison. Preserve shared type names, structural contracts,
effects and package boundaries. Publication, selection and admission still use the
complete identities and commitments.

When `source_digest` is all zeros (ordinary modular `.psi` artifacts), a flags
byte and dense 64-byte rows (`abi_hash`, `content_sha256`) follow the header.
Bit 1 indicates a projection of published proofs. Bit 3 indicates a nominal
lookup column. Reject all other bits, including the old interleaved-row and
bitmap-only formats.

When bit 3 is set, follow the dense rows with two bits per machine (low pair
first, zero padding to whole bytes), then the indicated payloads in slot order.
Split the machine roster into consecutive pages of 256 slots, including absent
keys. Slot numbers in a page fit in one byte; the last page can be short.

- 0: no lookup key, no payload.
- 1: first occurrence of this nonzero 32-byte nominal digest in the page;
  store the digest. Compare all bytes, even when prefixes coincide.
- 2: the same nominal family as an earlier slot on this page; store that
  slot's zero-based one-byte index. The target must have tag 1. Never alias
  ABI, content, evidence or graph rows.
- 3: invalid.

Reject empty columns, nonzero padding, repeated literal digests within a page,
and references to absent slots, aliases, self or later slots.
Ordinary compiler publications omit lookup keys for machines with no proofs,
counting both local and projected seals. This does not change the declaration
digest, machine slots, reverse graphs or the shipped stdlib layout.

The single `packed` body starts with the Build companion length and bytes,
per-machine **local** seal counts and delta-coded reverse ABI and body graphs.
If bit 1 is set, the next bytes select proofs already stored in Section 4:

1. One bit per publication seal in wire order (low bit first, unused high bits
   zero). The length is the Section 4 seal count rounded up to whole bytes.
   At least one bit must be set.
2. One ULEB128 selected count per machine, in machine order. Each must equal
   the number of selected rows owned by that machine.

Only select the same machine, obligation and canonical proof fingerprint.
The publication stands alone even when Section 6 is omitted. A different proof
for the same obligation remains local with the publication bit clear. Reject
a missing or mismatched publication, duplicate coordinates, or overlap of
selected and local obligations. The ledger commitment covers both sections.

The remainder describes only local proofs: a first-seen compact proposition pool,
columnar seal metadata (`obligation_delta`, `identity - 1`, `proof_system_marker - 1`,
`bit_bytes_len`, `literal_bytes_len`), hybrid recent/global and prefix-shared
hypothesis references, concatenated Oracle-PCC bitstreams and compact literal
streams. Reconstruct the machine's proofs in strictly increasing obligation order.
A mapped reader can skip the publication for local-only machines. On first
shared demand it may index the packed publication once; constructing proof
values for unrelated machines is unnecessary.

When `source_digest` is non-zero (shipped stdlib artifacts for zero-copy
`mmap` lazy loading), the header is zero-padded to the next 64-byte file offset,
followed by `count` 128-byte aligned machine rows (`u64` one-based MachineId, `u32`
first seal index, `u32` seal count, 32-byte ABI hash, 32-byte content SHA-256,
32-byte nominal machine identity hash, `u64` relative byte offset into the per-machine
evidence region, `u32` byte length, and 4 zero bytes), raw CSR `u32` ABI and body
reverse adjacency tables, a `u32` Build companion length + bytes, and the contiguous
concatenation of per-machine canonical `PSIOEVD\0` format-4 Oracle-PCC records (one
per non-empty machine in dense machine order) so `MappedProofLedger` decodes
candidate proofs lazily on demand for matched machines only. Records within each machine follow
strictly increasing obligation IDs. These candidate proofs have no execution
authority. Stage 06 checks their current subjects and premises independently.
The final 32 bytes are BLAKE3 over every preceding file byte, including the
envelope and padding. No other trailing data is valid.

## Debug map

A debug map is `PSIDBG\0\0` + `u16` format marker 1 + `u16` vocabulary marker
+ the 32-byte semantic-module fingerprint it presents + counted source files
+ counted sites. The fingerprint must equal the decoded module's identity:
presentation metadata binds the exact subject, never a different program.

A source file row is a `u32` file id + `u8` origin tag + `u64` byte length +
32-byte content digest + string path. A site row is a subject + `u32` file id
+ `u64` start offset + `u64` end offset. Files are strictly increasing by id,
sites strictly increasing by subject, every site references a file row whose
byte length covers its span, and every subject names an identity that occurs
in the module. Decoding rejects trailing bytes and requires byte-for-byte
re-encoding.

<!-- debug-source-origin-tags -->
| Tag | Source origin |
| --- | --- |
| 1 | User |
| 2 | Toolchain |

<!-- debug-subject-tags -->
| Tag | Debug subject | Id fields |
| --- | --- | --- |
| 1 | Machine | machine id |
| 2 | Block | block id |
| 3 | Operation | operation id |
| 4 | Edge | edge id |
| 5 | Value | value id |
| 6 | Contract | contract id |
| 7 | Obligation | obligation id |
| 8 | Place | place id |
| 9 | Claim | machine id + claim id |

## Optimization execution

The record is `PSIOEXE\0` + `u16` format marker 2 + `u64` selection byte
length + the selection bytes + input terminal identity + output terminal
identity. A terminal identity is `u16` vocabulary marker + 32-byte program fingerprint.
Decoding rejects trailing bytes, requires the empty selection set to leave
both input/output identities unchanged, and requires byte-for-byte
re-encoding.

## Mathematical proof evidence

A mathematical proof evidence record is `PSICORE\0` + `u16` format marker 5 + `u32`
level arity + the counted node table + the counted declaration signature +
the counted context + two `u32` root handles. It represents a self-contained
judgment that the local kernel can decide. Canonical receipt does not perform
that decision or confer admission authority. Declaration statements and bodies,
context bindings, and the claimed `term : expected` pair all name rows in one
shared term table.

<!-- proof-evidence-framing -->
| # | Framing field | Bytes |
| --- | --- | --- |
| 1 | level arity | `u32` level parameter count of the judgment |
| 2 | term table | `u32` node count + concatenated node bytes |
| 3 | declaration signature | Counted rows of `u32` level arity, `u32` statement handle, `u8` body presence (1 + `u32` body handle, or 0), then the declaration kind |
| 4 | context | counted `u32` binding handles |
| 5 | judgment roots | `u32` term handle + `u32` expected-type handle |

Each declaration kind starts with a `u8` tag. Its fields follow in table order.

<!-- proof-evidence-declaration-kind-tags -->
| Tag | Declaration kind | Fields after the tag |
| --- | --- | --- |
| 0 | Ordinary | — |
| 1 | Inductive | `u32` mutually defined type count, `u32` index within the group, `u32` parameter count, `u32` constructor count |
| 2 | Constructor | `u32` inductive declaration index, `u32` constructor index |
| 3 | Recursor | `u32` inductive declaration index |

Child handles in a node row reference earlier rows. The term table is a
postorder DAG whose nodes are keyed by their own wire bytes, so two encoders
of the same judgment emit the same table and producer-local aliases collapse
onto one entry. Signature statements and bodies enter the table first, in
signature order, then the context, then the judgment roots. A `Dummy` term
reachable from any root rejects the proof evidence. Decoding places no bound on term
or level nesting, requires every child index to precede its
parent, rejects trailing bytes, and requires the decoded proof evidence to
re-encode byte-for-byte — unreachable nodes and alternate tables cannot alias
one proof evidence.

<!-- proof-evidence-term-tags -->
| Tag | Term | Fields after the tag |
| --- | --- | --- |
| 1 | Variable | `u32` de Bruijn index |
| 2 | Sort | sort row |
| 3 | Pi | domain + codomain |
| 4 | Lambda | domain + body |
| 5 | Apply | function + argument |
| 6 | Sigma | domain + codomain |
| 7 | Pair | first + second |
| 8 | Fst | pair |
| 9 | Snd | pair |
| 10 | Two | — |
| 11 | TwoZero | — |
| 12 | TwoOne | — |
| 13 | CaseTwo | motive + zero branch + one branch + scrutinee |
| 14 | Id | ty + left + right |
| 15 | Refl | ty + value |
| 16 | IdEliminate | motive + base + endpoint + proof |
| 20 | Constant | `u32` declaration index + counted level arguments |
| 21 | Empty | — |
| 22 | EmptyEliminate | ty + scrutinee |
| 23 | Squash | ty |
| 24 | SquashIntro | ty + value |
| 25 | SquashEliminate | proposition + function + scrutinee |
| 26 | Box | ty |
| 27 | BoxIntro | ty + value |
| 28 | BoxEliminate | motive + body + scrutinee |

Unadorned names in the field column are `u32` handles into earlier table
rows. A sort row is one `u8` tag plus its level; a level is a small tree,
written inline with no sharing table.

<!-- proof-evidence-sort-tags -->
| Tag | Sort | Fields after the tag |
| --- | --- | --- |
| 1 | Type | level |
| 2 | Strict | level |

<!-- proof-evidence-level-tags -->
| Tag | Level | Fields after the tag |
| --- | --- | --- |
| 1 | Constant | `u32` value |
| 2 | Parameter | `u32` index |
| 3 | Successor | level |
| 4 | Maximum | level + level |

## Section identities

| Section | Identity and role |
| --- | --- |
| Semantic module | Domain-separated commitment to exact canonical bytes; excludes installation and debug evidence. |
| Optimization execution | Selection/output semantic provenance is rejoined at decoding. |
| Installation | Separate `PSIINST\0` bytes and identity, retaining realization evidence without granting admission. |
| Debug map | Replaceable presentation metadata bound to the exact semantic subject, never program meaning. |
| Interface summary (Section 6) | Public declaration, type, field, and 64-byte `MachineSummary` table with `abi_hash` and `content_sha256` commitments for O(summary size) cross-package loading without decoding full machine bodies. |
| Publication | Commits the published artifact identity to the exact declaration metadata and optional operation evidence. |

Each codec-emitted envelope opens with an eight-byte magic and a `u16` format
marker. A “yes” in the vocabulary column means the shared `u16` vocabulary
marker (143) follows immediately. A receiver rejects an unknown magic or stale
marker before reading any counted table. The installation record `PSIINST\0` is emitted
outside this codec.

<!-- envelope-markers -->
| Envelope | Magic | `u16` marker | Vocabulary field |
| --- | --- | --- | --- |
| semantic module | `PSITERM\0` | 346 | yes |
| canonical artifact | `PSIART\0\0` | 5 | no |
| operation evidence | `PSIOEVD\0` | 4 | yes |
| debug map | `PSIDBG\0\0` | 1 | yes |
| optimization execution | `PSIOEXE\0` | 2 | no |
| mathematical proof evidence | `PSICORE\0` | 5 | no |
| named mathematical exports | `PSIMEX\0\0` | 1 | no |

Section 6 modular proof ledgers use magic `PSIALN\0\0` with a `u32` revision field (`4`), documented in the proof-ledger section above; earlier revisions reject fail-closed.

The reconstructed manifest binds each present component under its own hash domain.
Absent differs from present-but-empty. Replacing valid nonsemantic evidence
preserves semantic identity while changing its own identity.

## Retained access custody

A source-derived access-view input binds Terminal machine/state/parameter
coordinates to hermetic source, policy, producing-plan-machine, and schema
identities; the policy/schema-derived view identity; exact access and binding
modes; a report-only compact coordinate; and the validated plan's
domain-separated layout/access/reach commitment.

Reject missing machines, owned access in this view role, non-hermetic identities,
zero required report coordinates or commitments, and rows not strictly ordered
by `(machine, runtime position)`, which includes duplicates. The row grants no runtime storage, accessor, provider, physical address,
or ABI authority.

## Installation and semantic-code attribution

Installation bytes bind semantic identity, target facts, exact profile/provider
decisions, complete emitted-image hash, and text-validation evidence. Retain
separate domain-framed strong digests for encoded compiler text, final compiler
text, canonical relocations, and their derivation. Compact fingerprints are
report compatibility, not substitutes for those commitments. Installation still
consumes separate admission and access authority; decoding yields an audit
projection, not an executable grant.

Effectful roots additionally retain the canonical function map, each privileged
port effect's service/operation/byte range, and each boundary settlement's exact
admitted execution binding and associated preceding realization. A settlement
emits no duplicate hardware effect. Reject missing, reordered, byte-drifted, or
raw-number-only realization evidence. Production uses the same admitted
provider executions as lowering and checks the complete emitted settlement
closure.

Emitted operations and return edges retain semantic site, operation ordinal,
function-relative offset, and byte count. Metadata-only settlement rows have
zero-byte intervals. This is replay/analysis provenance, not native instruction
cost or runtime charging. Structural call placement must preserve the
[borrow identity contract](../../../../../../wiki/spec/terminal-psi/structural_access.md);
it cannot stage every borrowed parameter as an owned copy merely because the
installation record can describe one.

### Register event service authority

All register events use canonical operation tag 121, followed by an
`OptionalId` service handle (`0` absent, `1` + nonzero `ServiceId` present),
the `u16` catalog operation identity, and its declared scalar input IDs
(including x86-64 `SoftwareInterrupt(vector)` at `0x700..=0x7FF`, with
`vector = tag & 0xFF` and zero scalar inputs). Legacy unprivileged tag 126 is
retired and fails closed with `InvalidTag("OperationKind", 126)`. The
no-authority observations (encoded under tag 121 with absent service) are
exactly `SystemRead(Rflags)`, whose semantics are the x86 PUSHFQ image, and the
`MemoryFence` ordering events 0x500–0x505 listed after the operation table. Both
decoding and structural admission reject any event whose service presence differs
from the catalog. Target and environment admission remain required; an absent
service supplies neither a target nor environment.

A canonical `Referent` step observes the current live reference descriptor and
then its authenticated backing. Every crossing retains its exact carrier.
Executable observations independently require live readable access; write-only
reads reject. Typed predicate/postcondition geometry itself grants no read,
including for an initialized write-only destination. Borrowed formal entry
access is represented by the root declaration and does not add a physical
descriptor step. The path grants no pointer, loan, lifetime, case or membership authority.
Substitution retains every crossing under the actual prefix. Descriptor writes
and possibly aliasing backing writes invalidate dependent observations; an
inline-owner framing or byte-offset query cannot treat a pointer crossing as
an inline child. Existing path tags retain their encodings.

Closed reach declaration-kind rosters use bytes: `0` Type, `1` Const/value,
`2` Proposition, `3` callable Machine, `4` requirement declaration identity,
`5` implementation. These are declaration categories, independently of the
substituted argument list. Invocation and capture rosters must match their
complete argument telescopes, including unused slots. Nominal callable bindings
also retain their trait's complete category roster and argument identities;
scoped owner references use the same alpha-normalized binder positions as the
surrounding application. Structural callable bindings have no trait arguments.

A checked machine specialization additionally carries a `bool` expected-capture
flag. If present it contains the capture's template identity index, 32-byte
template commitment and 32-byte capture-application commitment. The separate
closed-reach capture payload must be present exactly when this declaration
receipt requires it, and all three coordinates must agree. Every emitted checked
specialization retains a closed-reach application, even with no call markers.

## Static observation profile

The wire codec encodes and decodes the static observation profile bound to one
validated Psi module. Its header contains the literal bytes of
`omega.terminal.observation-profile.v2`, a little-endian `u16` schema version
(2), the module's `u16` vocabulary marker, and its nonzero 32-byte semantic
fingerprint. Six consecutive groups follow in wire order, each starting with a
`u32` row count (always `1` for entry; explicit `0` when a later group is
empty). Every row starts with its group's fixed one-byte tag. Site coordinates
are three nonzero `u64` IDs in machine, block, and operation or edge order.

| Group in wire order | Tag | Payload after the tag |
| --- | --- | --- |
| Entry (one row) | 1 | Entry machine, scalar and structural input schemas, result schema |
| Crash edge | 2 | Edge coordinates, cause (1 Trap, 2 Abort) |
| Boundary crash | 4 | Operation coordinates, boundary ID and identity text, canonical crash-route bucket |
| Trapping operation | 5 | Operation coordinates, Trap cause (1), failure denotation |
| Ordinary event | 3 | Operation coordinates, event kind, boundary or service ID and identity text, argument schemas, result schema |
| External termination | 6 | Edge coordinates, public requirement ID and identity text, completion kind, argument schemas |

<!-- observation-row-group-tags -->
| Tag | Observation row group | Expected in group |
| --- | --- | --- |
| 1 | Entry | Entry (count must be 1) |
| 2 | CrashEdge | Crash edge |
| 3 | OrdinaryEvent | Ordinary event |
| 4 | BoundaryCrash | Boundary crash |
| 5 | TrappingOperation | Trapping operation |
| 6 | ExternalTermination | External termination |

<!-- observation-comparison-tags -->
| Tag | Observation comparison rule | Fields after the tag |
| --- | --- | --- |
| 1 | Exact | scalar or structural carrier schema |

<!-- observation-input-kind-tags -->
| Tag | Observation input schema | Fields after the tag |
| --- | --- | --- |
| 1 | Scalar | comparison tag + closed fixed scalar type |
| 2 | Structural | comparison tag + structural type ID + multiplicity + access + counted root domain IDs + zero projected count |

<!-- observation-result-kind-tags -->
| Tag | Observation result schema | Fields after the tag |
| --- | --- | --- |
| 1 | Unit | none |
| 2 | Scalar | comparison tag + closed fixed scalar type |
| 3 | Structural | comparison tag + structural type ID + multiplicity + access + counted root domain IDs + zero projected count |

<!-- observation-trap-denotation-tags -->
| Tag | Observation trap denotation | Fields after the tag |
| --- | --- | --- |
| 1 | Add | fixed result integer type + fixed operand integer type |
| 2 | Subtract | fixed result integer type + fixed operand integer type |
| 3 | Multiply | fixed result integer type + fixed operand integer type |
| 4 | Divide | fixed result integer type + fixed operand integer type |
| 5 | Remainder | fixed result integer type + fixed operand integer type |
| 6 | ShiftLeft | fixed result integer type + fixed count integer type |
| 7 | ShiftRight | fixed result integer type + fixed count integer type |
| 8 | Convert | fixed result integer type + fixed source integer type |
| 9 | NonFiniteFloat | IEEE float format |

<!-- observation-event-kind-tags -->
| Tag | Observation ordinary event kind | Fields after the tag |
| --- | --- | --- |
| 1 | BoundaryCall | boundary ID + non-empty identity text |
| 2 | PortWrite | service ID + non-empty identity text |

<!-- observation-external-completion-tags -->
| Tag | Observation external completion kind | Fields after the tag |
| --- | --- | --- |
| 1 | ProcessExit | counted argument schemas (`i32` status) |

Public identity text uses the declaration wire's length-prefixed UTF-8 encoding
and must be non-empty. Argument schemas use one counted list in declaration
parameter order. Group 5 rows require `CrashCause::Trap` (tag `1`); `Abort`
rejects. Each group's rows must appear in strictly increasing coordinate order
(with cause tie-breaker for boundary crashes) with no duplicates. The receiver
decodes the supplied bytes into typed rows, independently reconstructs the
profile from the validated module, and compares every group and the complete
canonical encoding, rejecting unknown tags, zero commitments, malformed
schemas, changed associations, and trailing bytes.
[Failure denotations and comparison rules](../../../../../../wiki/spec/terminal-psi/observations.md)
