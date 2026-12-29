# Measuring instruction selection in encoded bytes

The [follow-up run](placement_measurements.md) describes the placement format and independent placement proofs. The [occurrence checks](#checking-each-occurrence) require a newer capture. This page preserves the first baseline.

A fast instruction can be larger than two slow ones. A minimum under the [latency reference](../tests/dag_oracle.rs) therefore cannot answer how often the selected graph has minimum encoded size.

Compare the production extraction plan and an independent demand search on the same saturated graph. Measure both with the target encoder under the same fixed register convention. Charge one instruction per demanded class, including a shared class only once. Keep root multiplicity in the input. Track emitted copies and the final decision to retain the original region separately.

The denominator includes every pure region visited. A missing graph, an unknown encoding or a search limit costs coverage. A million visits to one graph still represent one unique graph. A decision with a smaller cost than an established minimum invalidates the comparison.

These results concern choices exposed to the graph extractor. Earlier missed facts, absent legal alternatives, physical register allocation and program correctness need separate checks. A perfect extraction score would leave all four questions open.

Prior to replay, the [identity checks](../bytes/byte_replay/identity.rs) inspect all alternatives, including unselected ones. They reject conflicting literals, invalid scalar shift counts, extension widths, bit fields, scales and malformed immediate operands. An offset, a constant multiplication and a left shift can describe the same expression. For alternatives with the same single input, replay compares the factor and offset modulo 2^64. For example, shifting left by 16 agrees with multiplication by 65,536 for every input. A factor of 65,537 gives a different answer at 1 even if both encodings cost seven bytes.

The comparison count covers adjacent forms grouped by source within each class of a distinct trace key. It excludes operations outside that arithmetic subset and alternatives with different input identities. A single literal can still be wrong without contradicting another alternative. The trace records operation IDs and byte counts, so comparing that literal with its original definition requires an independent input record. These checks do not certify the entire graph, prices or completeness of the catalog.

### Checking both immediate forms of subtraction

A recorded plan can still score as optimal after an unselected alternative
disappears. For each recorded register subtraction with a nonconstant left
class and an encodable positive right literal, the [identity check](../bytes/byte_replay/identity.rs)
requires both subtraction by that literal and addition of its negative.
Both choices need a byte price and the original left class. The checker
derives eligibility directly from the signed 32-bit positive range on x86-64
and the 12-bit field with optional 12-bit shift on Arm64.

The `DAG identity` report counts `subtraction_pairs` across visits, including
repeated graphs. A zero count means the trace provides no examples. This
check assumes the register subtraction and constant are present. It cannot
detect removal of the entire class or prove that a recorded price is correct.

```sh
timeout 360 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::identity < /dev/null
```

## Verification closure

A minimum-cost graph can still compute the wrong result or lose a proof. Qualify each compiler, target, instruction family and capture revision separately. Save the ordered trace hashes, build options, input roster and verifier revision. Count occurrences before graph deduplication. Report unsupported families outside the declared domain and missing observations inside it. An empty population earns no coverage.

| Priority | Acceptance within the declared domain | Mutation that must fail |
| --- | --- | --- |
| P0 | Bind every operand to its original definition and ordered use. Carry the source clause, value mapping and edge scope for every range premise. Independently check every result. | Substitute a different definition of the same width or apply a guard on the opposite edge. |
| P0 | Account for every incoming proof occurrence exactly once by matching its accepted identity and subjects, checking transport or proving discharge. | Reuse one token twice or reverse a subtraction. |
| P0 | Reconcile calls, suspensions, resume edges and each argument position against the upstream roster through final placement. | Drop a resume edge or exchange equal-width arguments. |
| P1 | Enumerate admissible alternatives independently from the [catalog](catalog_audit.md), including x86 shifts. Recheck [extraction and placement](placement_measurements.md) for every region after any change. | Omit a cheaper legal form or overwrite an input before its last read. |
| P1 | Run the same positive and mutated inputs through the Rust and Omega verifiers. Check both verdicts and occurrence counts against independent expectations. | Accept a mutation in one compiler or silently exclude its unsupported cases. |
| P2 | On matched hosts and workloads report ordinary compile time, capture overhead, verifier time and generated program time separately. | Reject comparisons that mix builds, targets or workloads. |

For each new optimization, include its producer evidence, independent check, positive case and adversarial mutation in the same change. Preserve facts in the lowering representation at their owner. A verifier may derive a consequence independently but must reject a missing premise. Keep the source checker authoritative. Run these audits at verification boundaries so ordinary compilation can reuse established facts.

## Checking each occurrence

A move of zero and a move of one can both cost five bytes. The graph and its cost cannot distinguish a correct move of one from a substitution for zero. With `dag-bytes`, the compiler records the selected input before transforming a function and the outcome of each region. [Replay](../bytes/byte_replay/correspondence.rs) checks the occurrence before sorting or deduplicating graphs.

- `DAGPASS2` extends the admission roster with register classes, scalar types, origins, defining sites, entry bindings, ordered reads and writes, and successor roles. The reader counts uses across the entire function. It independently identifies incoming literal definitions and checks the instruction, operand and provenance identities of each span against this inventory.
- `DAGBYTES5` retains the architecture, visit, block, start and width. Its additional field records the scalar class, live implicit units, constant premises, incoming rows, external register numbers in serialized graph order and winning rows. A retained original uses `=`. Per-row prices must sum to the recorded sequence prices. Joined spans remain unsupported. This diagnostic format uses Rust debug spellings and has no cross-version compatibility promise.
- The reader identifies each demanded definition by subtracting internal reads from total uses. It checks output order, external last uses and repeated output multiplicity. An external input can share a home with a result if its last original read occurred at or before that result. A rewrite must finish reading that input before or at the new write. A scratch definition may not overwrite another pre-existing register.
- Over wrapping 64-bit words, the verifier sorts monomials and adds coefficients modulo 2^64. Equal polynomials suffice for equality on all inputs. It interns opaque operations by full normalized operands and operation parameters. It distinguishes signed and unsigned right shifts. Failure to normalize to identical terms can also mean that an additional range or bit identity is needed. The check uses neither the production matcher nor its extraction decision.

Only the selected scalar subset can earn a correspondence count. A retained isolated select must use the target condition flags, the same predicate and both ordered operands. Single-definition copies may expose a literal from a different region. The register inventory includes any available parameter interval and its source value. An independent interval calculation can explain a dropped extension under that premise. These conditional results remain unsupported in the strict count because replay does not prove the premise itself. Unsupported forms, effects and resource limits remain unproved. Traces require version 4 or 5 witnesses and their matching census. The optional strict gate requires every occurrence to have a successful witness. It cannot be enabled retroactively by combining an old graph with rows from a different build.

Every nonempty rewrite must preserve the set of operation, value and obligation references. On checked spans, `checked_exact_facts` reports incoming exact arithmetic facts, retained matches and absent tokens separately. It matches the obligation and 32-byte fact identity with the exact arithmetic operation and both ordered values, expanding immediate forms to a second operand. It reports reversals for multiplication and addition separately because swapping their operands preserves the mathematical result and the overflow predicate. It rejects a substitution or reversal in subtraction.

An erased instruction leaves an absent token even when its obligation can be proved independently. After matching each retained occurrence once, both fact comparators check the remaining operands for addition by zero, subtraction of zero or equal operands, and multiplication by zero or one. These operations cannot overflow under either signed or unsigned arithmetic. For example, subtracting zero from an unknown value is safe. Subtracting the unknown value from zero can overflow. Equal low words of the two results alone cannot discharge a proof. The verifier checks the rewritten outputs separately.

For indexed traces, the Rust verifier also checks erased operations whose
original operands and result each have a unique fixed integer definition
of 8, 16, 32 or 64 bits. It bounds constants and masked terms independently
of entry ranges. Both operands and the mathematical sum, difference or
product must stay in 0 through 127, the range common to all those signed
and unsigned carriers. For example, a four-bit mask followed by additions
of one and two yields intervals of 1 through 16 and 3 through 18. Both
additions are safe. If a register type is missing or an interval falls
outside this range, this rule gives no credit. The Omega bridge exposes
`compare_bound_indexed_exact_facts` for this rule. Provide one original
binding per fact, a register inventory and the algebra value for each
register. It checks operand identities, immediate bits and the destination
producer before using masked bounds. The other comparison entry points
only discharge universal identities. The caller still owns the link
between the original selected stream and those input tables.

For an indexed unsigned 64-bit subtraction by an unsigned immediate,
the Rust verifier also checks whether a branch forces a sufficient
lower bound on the original word. It follows up to 64 unique predecessor
edges. The compare must use the same register and set the flags read by
the adjacent branch. Its non-less arm must lead to the subtraction.
An instruction writer must be unique and precede the compare in its
block or dominate that block. A block parameter can also supply the
word if the comparison runs in the parameter's own non-entry block.
Every incoming edge must assign the same parameter exactly once. The
arguments may differ because the comparison observes the selected value.
No instruction or other edge may write the register.

For an indexed unsigned word addition the Rust verifier can also bound
both full operands. An unsigned register comparison of a local literal
against a word establishes an inclusive upper bound on the non-less
edge. The comparison must use the unique literal definition in its
block. Check the comparison and branch flag units and the forced path
to the use. Follow dominating single writers through copies, products
and sums, checking for overflow at each step. A narrow copy destination
alone cannot constrain the original word. Missing comparisons in older
captures provide no such bound.

An unchanged exact unsigned subtraction by a positive constant also
bounds its result. Given the retained subtraction obligation, subtracting
`amount` produces at most `u64::MAX - amount`. A subsequent unsigned
increment by at most `amount` therefore fits. Require a previously
checked single-instruction indexed keep in the same visit, a unique
dominating result and the actual immediate. This implication preserves
the original subtraction obligation. It does not prove the subtraction
from scratch or transfer its token to the addition.

The optional `edges1` section follows `flow2`. Each block records its
selected identity and terminator, then one frame per successor in control
order. Each frame gives the selected destination, source block target,
byte length in the flat edge register stream and ordinary scalar triples
(argument register, parameter register, parameter value ID). The verifier
checks those pairs against the register walk and the target against the
control graph. It matches the declaration's selected block, source block,
parameter position and value ID. Older captures without these frames
earn no parameter discharge. A join after the comparison, a signed
comparison or missing control evidence cannot supply this proof. An
unused result alone earns no discharge.

The Rust report keeps `absent = input - retained`. The `exact_disposition` line splits that count into `discharged` and `unresolved`. A commutation is a subset of retained occurrences. With `OMEGA_DAG_EVIDENCE=1`, a direct check with absent tokens also emits `DAGDISCHARGE1 <file-index> <line-number> <discharged> <unresolved>` using the same coordinates as `DAGEVIDENCE1`. Conditional and unsupported regions earn no discharge credit.

Set `OMEGA_DAG_REQUIRE_EXACT=1` to require complete instruction correspondence and zero unresolved exact arithmetic occurrences. The gate starts at the captured selected function. Upstream obligation admission, call coverage, catalog completeness and price minima require their own checks. The Omega comparator exposes `discharged_count` on a successful comparison. Check its status before subtracting retained and discharged counts from the input.

```sh
timeout 1800 mbx build --release -p omega -p selected-instructions-to-selected-instructions --features selected-instructions-to-selected-instructions/dag-bytes < /dev/null
timeout 180 target/release/omega build --target windows_x86_64 --build-dir target/dot-observation samples/programs/arithmetic/dot_product/build.omg < /dev/null 2>target/dot.trace
OMEGA_DAG_TRACES="$PWD/target/dot.trace" timeout 360 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::compare_production_traces -- --nocapture < /dev/null
timeout 360 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::correspondence < /dev/null
```

Repeat the replay with `OMEGA_DAG_REQUIRE_IDENTITY=1` to require complete scalar coverage. Record the denominator before interpreting failures. Capture overhead belongs outside production timing.

The trust boundary is the incoming selected function. The inventory records types and provenance for diagnosis. Equality of scalar bit patterns alone cannot validate upstream checked Psi lowering, prove exact arithmetic premises, establish that all legal tiles were offered, independently price their encodings, or validate the register allocator's final homes and spills. Each needs separate evidence.

### Verify proof origins through extraction

Two additions can share a result but have distinct proof obligations. In `DAGBYTES5` the extractor records which original occurrence supplied each emitted exact operation. For a local rewrite, `origins` lists zero-based ordinals among incoming exact operations in emitted exact-operation order. For example, `2,0` consumes the third and first original proofs. The second still needs a disposition. A dash represents an empty list. Kept rows use their original identities. Joined regions remain unsupported.

The verifier binds incoming rows to the function inventory and evaluates both sequences. It checks the indicated operation, accepted fact, obligation and operands before consuming the occurrence. Reusing an ordinal fails even if the facts are identical. Swapping operands is allowed only for addition and multiplication. The Omega bridge accepts the same ordinals through `compare_indexed_exact_facts` on typed fact arrays. It does not read Rust trace text.

The `DAG proof_coverage` report counts exact operations from the original region inventory before judging correspondence. Rejected and unsupported occurrences remain in `unchecked`. The accounting identity is `observed = unchecked + retained + discharged + unresolved_checked`. This denominator covers observed regions only. The stage census must also pass.

The `DAG lineage` report counts all regions by format and checked transports separately. `OMEGA_DAG_REQUIRE_LINEAGE=1` requires a nonempty set of checked transports, complete correspondence and exact accounting, and rejects every legacy region. Version 4 lacks the origins field and uses search only for historical comparisons. Never infer a new roster from an old capture.

Capture one x86-64 region with two identical sums and different obligations, then verify the recorded stage boundaries and proofs.

```sh
timeout 600 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib duplicate_live_out_exact_adds -- --nocapture < /dev/null > /tmp/omega-origin.log 2>&1
grep -E '^DAG(PASS2|BYTES5|STAGE1|FUNC1) ' /tmp/omega-origin.log > /tmp/omega-origin.trace
OMEGA_DAG_REQUIRE_LINEAGE=1 OMEGA_DAG_TRACES=/tmp/omega-origin.trace timeout 360 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::compare_production_traces -- --nocapture < /dev/null
```

### Find a replay verdict in the original trace

Set `OMEGA_DAG_EVIDENCE=1` when running the replay above with `--nocapture`.
For each audited region the reader writes one stderr record such as

```text
DAGEVIDENCE1 0 210 scalar 1 0 0
```

The first two numbers are the zero-based index in `OMEGA_DAG_TRACES` and the
one-based line number in that file, counting every line. Keep the ordered path
list and trace hashes with the results. Join by position even if several regions
have identical graphs. The example checks a scalar region with one original
exact-operation pair, none retained and no commutations.

The last three fields count input pairs, retained pairs and commutations among
retained pairs for `scalar` and `packed` checks. A dash means unavailable.
The `transfer` label identifies only the separate transfer verifier. The
aggregate scalar count includes these checks. Scalar and packed checks
that verify a transfer directly retain their original labels. A `conditional` result needs entry evidence and stays in the
unsupported total alongside `unsupported`. A `rejected` result still fails
replay. The records precede the final inventory and price checks. Retain
the exit status and aggregate reports even if every observed row passes.
An inventory assertion can stop replay before a record is written.

### Checking forwarded scalar arguments

Set `OMEGA_DAG_CALLS=1` with `OMEGA_DAG_COVERAGE=1` on capture and replay to audit ordered scalar arguments across structural rewrites. This requires a build with `dag-bytes`. Capture also emits the control-flow inventory. Replay requires a table for each input stage and refuses a missing or late table. Omit the option for earlier captures.

Before rewriting, the compiler records a `DAGARGS2` table. Its header gives the input stage serial, the scalar argument count in reachable invocations and the number recorded as forwarded. Each row gives the caller, operation, direct callee, zero-based argument position, callee value, caller parameter position, actual value, entry evidence and scalar type. An unambiguous direct call forwarding a parameter of the same type can supply a row. A local computation or ambiguous call contributes to the total without supplying a row.

A candidate copy has a single operation in common with its block terminator and the block has a successor. Its source comes through a unique entry-block copy of a caller parameter. Its destination names a formal position. Replay compares the caller's actual value, both positions, the receiver value and the scalar types. Swapping two unsigned halfwords can preserve both widths and prices while changing each helper's input.

Nested expansions can inherit their parent's operation and formal numbering. The entry field records `leaf` when the callee has no reached invocations. Otherwise, for an entry beginning with consecutive copies followed by an immediate or zero comparison, the compared parameter can carry the copy count, zero-based ordinal and comparison opcode. Replay looks for the same sequence, operation, immediate and direct use of the receiver. All other nested cases carry `nested` or lack a matching sequence. Count these copies and their differences separately as unresolved. A disagreement on an identified copy stops the audit for inspection.

On x86-64, combine `OMEGA_DAG_PSI_ENTRIES=1`, `OMEGA_DAG_REQUIRE_SEALED=1`,
`OMEGA_DAG_REQUIRE_VISITS=1` and `OMEGA_DAG_REQUIRE_FINAL_OPERANDS=1`
with the argument audit to resolve groups of nested copies. The verifier
derives the ordered arguments and a callee entry test of the form
`unsigned_constant < u64_parameter` from sealed Psi. The adjusted threshold
must fit in 16 bits. For direct calls with register forwards in this domain,
a published caller with an omitted callee needs a unique matching group
at every visit and at publication. The verifier checks consecutive copies,
caller entry views, unique writers, formal positions, the compared receiver,
the immediate, the flag dependency and the unsigned branch. A computed
comparison input identifies the group by its value and writer. This check
does not establish the computation of that input. Other computed arguments
are outside the group. The `DAG guarded scalar groups` line counts these
calls and their forwarded slots once, regardless of visit count.

The `DAG inline arguments` line counts distinct slots with agreement and observed copies separately. The `without_inline_copy` count includes retained calls. A slot can have multiple copies. This structural check cannot distinguish identical nested sequences, detect every missing copy, establish a bijection of expansions or prove physical ABI delivery. It supplies no range premise or additional credit in region, token or price measurements.

### Invocation evidence before claiming entry bounds

DAGARGS2 counts scalar arguments and records only direct parameter forwards.
An absent row cannot rule out another incoming argument. Set
`OMEGA_DAG_INVOCATIONS=1` when capturing with `dag-bytes` to retain the
execution summaries and both selected call inventories. Keep
`OMEGA_DAG_CALLS=1` and `OMEGA_DAG_COVERAGE=1` for the existing argument
and pass records.

With both `OMEGA_DAG_REQUIRE_SEALED=1` and `OMEGA_DAG_REQUIRE_VISITS=1`,
a changed set of bodies requires a complete DAGBODY1 record. The verifier
compares the original and published machine IDs, checks the entry against
the sealed bytes and protects roots and indirect targets from every scope.
An omitted machine must have an ABI, no entry or publication protection,
at least one original direct caller and no surviving direct calls. The
omitted machines must form an acyclic subgraph. Missing evidence, unresolved
targets and new machines fail the check.

`DAG body liveness` counts omitted machines and their original direct call
sites. This check establishes when the published graph can dispense with
the original entry points under the supplied ABI and publication facts.
It does not prove the replacement computations or discharge obligations
in their copies. The incoming stack and region coverage checks still
require their own evidence.

With final operands and sealed invocations enabled, a change in the body
roster also triggers an inventory of omitted computations. The audit uses
the sealed main execution scope and checks each original direct operation
call against its Psi position and target. It compares the complete sorted
list of these calls with the input contracts. Other call forms are counted
separately. This mode requires canonical Psi and a single execution scope.

Each original call from a published body to an omitted body contributes
one static path. Each outgoing call to another omitted body contributes
the caller's path count. Propagation stops at published bodies. A shared
helper can therefore contribute many occurrences of one source operation.
These are potential copies before simplification, not dynamic executions.
Counts use checked arithmetic and the verifier never materializes the
expansion tree.

`DAG omitted inventory` separates all Psi operations from distinct selected
operation references and weights both by the number of paths. The verifier
rejects references outside the original machine and missing references
outside the structural forms listed under `DAG unselected structural`.
The `DAG structural consumers` line reports input-side evidence. Each
unselected length must read a whole borrowed byte view and have one scalar
use in the same block. The next operation, allowing an intervening integer
literal, must use that exact value in a selected comparison, subtraction,
byte read or byte write. Byte accesses must name the same place and a write
requires mutable access. The length check counts scalar operands across the
machine, including terminators.

Each unselected shared copy must reach a direct call followed by a release
of that temporary or transfer to a block parameter with the same root.
The verifier checks the interval from copy to use, type, access and cleanup
and pairs the releases in block order. These checks establish input
relationships only. They give no credit for a replacement register, a
removed bounds check or the computation of an inlined result.

To compare the original inventory against a full-body control, set
`OMEGA_DAG_REQUIRE_PAIRED_INPUT=1` and supply exactly two paths in
`OMEGA_DAG_TRACES`, control first. Both must contain one stage with
one visit per published function, canonical Psi, argument tables, sealed
invocations and final operands. Only the second may remove bodies and
it must remove at least one. The verifier compares Psi fingerprints and
ordered input stage, function, argument, call, contract and ABI records.
It rejects a changed reference even when the new inventory by itself has
a plausible consumer. An identical error in both inputs can escape this
comparison. Run strict proof checks separately on each eligible capture.

`expected_calls` counts paths ending at a published target or a non-machine
call. `matched` counts unique published calls whose checked origin chains
cross only omitted bodies. `DAG unmatched call` identifies deficits by
original machine and site. A call can disappear after simplification or
inlining a still-published target. Paths crossing a published body count
separately under `beyond_retained`. Neither case proves a valid removal.

For x86-64, `DAG nested structure` partitions unmatched direct calls.
Consider a removed helper with one call to a retained target when all
incoming sites are in published bodies and all those paths are unmatched.

`DAG unreachable nested call` reports a path that sealed Psi rules out.
The caller supplies an unsigned literal of up to 64 bits. The helper
compares that parameter for equality with a literal of the same type.
Require the call to be reachable before fixing the branch and unreachable
after fixing it, including through loops and alternate predecessors.
Check the selected actual and its literal materialization and copy to the
formal at both the optimizer visit and publication. This establishes source
unreachability for that invocation only. It gives no credit for the machine
code on the taken path.

For remaining paths to a retained leaf, require a unique matching loop at
each outer operation at both snapshots. The comparison follows ordered
successors from the retained leaf's first branch, checks the common exit
and rejects external entries into the loop interior. It compares recorded
opcodes, including immediate values and exact fact identities, and requires
a bijection of computation registers preserving class, type, source value
and definition site. Each snapshot uses its own register numbering.

`DAG nested leaf` reports computation rows and visit rows carrying exact
facts. `visit_returns` and `published_returns` count scalar exits at
each snapshot. The retained leaf must return its final computation,
optionally through one copy. Each corresponding exit must copy the paired
computation into the same caller register. Require an empty join and an
immediate copy from that register on resumption. Both caller registers
must identify the outer call's scalar type, value and node in sealed Psi.
An edge assignment to the shared result register invalidates the match.

`visit_assignments` and `published_assignments` count matched scalar
assignments inside the loop. Resolve the retained leaf's edge arguments
simultaneously after its copies, allowing one intervening move-only jump.
Read the inlined copies in execution order and compare every destination
and its original source using the computation register mapping. Require
each scratch register to have one definition and one use in the transfer.
Reject extra writes, interleaved moves, copies on conditional branches
and missing edge evidence. Counts include assignments that preserve a
register's previous value.

`initial_scalars` counts the initial loop parameters checked at both
snapshots. The removed helper must supply unsigned literals of at most
64 bits from the call block. Follow the retained leaf's register inputs
and private copies to the first header assignment in sealed Psi order.
Require a single external predecessor of the inlined header, tagged with
the outer call. Each mapped scalar destination must receive one copy from
a local materialization of the required constant. Equal unsigned values
can share that instruction across widths when its source is one of the
sealed actuals and the destination retains its own declared type.

`structural_arguments` counts whole-place inputs checked at both
snapshots. Follow the leaf's structural parameters through the removed
helper to the outer call in sealed Psi. For a shared leaf copy, also
check the interval before use. Match each selected x86-64 register input
to its parameter slot. Require either a forwarded pointer with unique
writers dominating each read or the two 64-bit loads of a borrowed byte
view at offsets 0 and 8. Check the caller's producing operation and
place, the frame or image address and the mapped consumer registers.
Frame dimensions come from the selected call contract. This comparison
does not prove the bytes stored in those locations or their final layout.
Unused address calculations contribute only their offsets.
Rows with omitted opcodes supply operand relationships alone. The check
does not establish full semantic equivalence or later uses of the result.
The original unmatched call count remains visible.

Join each record to DAGSTAGE1 by serial within a single capture. Read the
space-separated prefix before the first tab. Subsequent fields are
revision-specific Rust debug output. Preserve empty lists and duplicate IDs.

* DAGBODY1 records the input serial and entry, followed by one field per
  input machine in machine order. Each field contains the machine ID and
  five colon-separated bits for entry normalization, ABI availability,
  assembly return, hardware entry and a published callable descriptor.
  These are selected contract inputs. The record carries no decision on
  which bodies to remove.
* DAGEXEC1 records the input serial, independent entry count and byte
  count, followed by the execution identity and target. DAGSEALED1 records
  the serial, zero-based chunk index and hex-encoded native execution
  facts. Concatenate in order, 4,096 bytes per chunk except the final
  chunk. An unavailable execution contract gives no evidence. These bytes
  contain private program metadata. Recording them temporarily allocates
  one encoded copy plus a chunk of hex output.
* DAGREACH1 records the serial, scope, invocation count and scalar slot
  count, followed by roots and reached machines. Scope is main or a separate
  entry machine. Do not sum occurrences across overlapping roots.
* DAGINVOKE1 records the serial, scope, zero-based invocation index, caller,
  scalar count and comma-terminated actual IDs in order. The list is empty
  for zero arguments. The remaining fields give the site, operation,
  boundary, target, reached target, selected machines, successor and position.
* DAGABI1 records each selected serial and machine, instruction and contract
  call counts, scalar formals and ABI parameters. DAGCALL1 identifies the
  block, instruction and body or terminator location. It retains the kind,
  operands, implicit uses and definitions, clobbers, provenance and operand
  registers. DAGCONTRACT1 independently enumerates contracts by index and
  instruction ID, preserving the owner, inline path, source, target,
  arguments, parameter placements, requirement obligations and effect.

The before and after snapshots alone cannot identify a call during an
intermediate visit. With the same invocation option, join the following
records to DAGPASS2 by visit serial and machine within this capture.
Emission order may vary across threads.

* DAGVISIT1 gives the visit serial, machine, call instruction count and
  contract count, including visits that bypass region formation.
* DAGVISITCALL1 and DAGVISITCONTRACT1 use the respective DAGCALL1 and
  DAGCONTRACT1 fields with a visit serial instead of a stage serial.
  The call block is a selected block ID. Recover the block ordinal from
  the roster before comparing a position in a region or flow2.
  Match the instruction identity within this visit. Check every call and
  contract independently before following an argument.
* For a visit with bindings, DAGPASS2 includes selected call opcodes,
  integer indexed loads (including signedness, offset and scale where
  present), and single integer loads from pointers and frame slots.
  The roster still marks excluded instructions and settlements. These
  opcodes do not make a memory operation eligible for extraction.

With invocation capture enabled, set `OMEGA_DAG_FINAL_OPERANDS=1`
to record every output function, including functions without calls.
DAGFINAL1 follows DAGFUNC1 and precedes the call records. It carries
the output serial, machine and register, instruction and successor
sections from the same snapshot. Use these local instruction and
register numbers when tracing a final writer. A visit's numbers can
refer to unrelated instructions in the output.

A recorded load width alone does not prove the whole word at the callee.
Check the extension, the reaching definitions, the ordered argument and
its placement on every path to the receiving parameter. An absent opcode
in an earlier capture remains unknown.

This roster covers ordinary selected call contracts and instructions
with a selected call target. Normalized foreign calls have a different
contract and are outside this diagnostic.

Check projections against the sealed summary. Match the selected instruction
and its contract by serial, machine and instruction ID. Account for implicit
inputs, fragments and structural argument positions before relating a
scalar slot to a register. Follow reaching definitions through any copies.
Missing, duplicated or unresolved links cannot establish a caller bound.
The execution summary belongs to the optimized unit. Establishing original
checked Psi identity requires a separate comparison with the checked artifact.

## First paired run

The Windows host compiled every non-negative application manifest in `samples/programs/algorithms` and `samples/programs/arithmetic` that declared both Linux architectures at base `3db0383b1367`. Of 33 manifests, 32 completed for both targets. The ordinary compiler timed out on `dutch_flag` for both. That is a missing input, so these data cannot qualify a release. The before and after binaries used the same source tree apart from the work here. The correction was tested at `b24715919f70` before the final rebase.

A duplicated external result exposed an uncharged preservation copy. For two live outputs, the graph has a single free input. The emitter needs three copies when it routes both destinations through a temporary. The original two instructions were cheaper. [The regression](../tests/dag_tests.rs) failed before the fix. Selection now plans the scratch copies once, charges them before committing and uses that plan in emission. It declines a pressure-only tie when the graph does not represent the preservation lifetime.

| Metric | Linux x86-64 | Linux Arm64 |
| --- | ---: | ---: |
| Visited regions | 3,302 | 3,292 |
| Distinct captured extraction graphs | 288 | 292 |
| Distinct graphs with choices | 28 | 26 |
| Proposals at minimum among scored keys | 286 / 286 | 292 / 292 |
| Uncaptured visits | 26 | 26 |
| Ineligible proposals | 2 | 0 |
| Rewrites larger than input, before → after | 28 → 0 | 18 → 0 |
| Retained model bytes, before → after | 17,895 → 17,799 | 19,372 → 19,288 |
| Certified unique region decisions, before → after at minimum | 254 / 260 → 260 / 260 | 266 / 272 → 272 / 272 |
| Certified unique coverage, charging uncaptured visits | 260 / 346 | 272 / 343 |
| Certified visits, before → after at minimum | 3,025 / 3,034 → 3,034 / 3,034 | 3,086 / 3,095 → 3,095 / 3,095 |
| Certified excess bytes across visits, before → after | 33 → 0 | 44 → 0 |
| Unproved placements across visits | 242 | 171 |
| Remaining gap to relaxed bound across visits | 777 bytes | 808 bytes |

A region can have different fallback costs for the same graph. The 320 and 317 distinct region keys therefore outnumber the graph keys. The unresolved placements are 60 x86-64 and 45 Arm64 keys. Each still has a witness for the relaxed problem. After the correction, the reference has no witnessed miss among the certified cases. That result depends heavily on which placements can be certified. The target of 99% coverage is unmet and the million-graph corpus is still open.

The ordinary and traced compilers produced identical images in all 64 initial pairs. Summed build times across the 32 samples were 44.139 s ordinary and 43.914 s instrumented on x86-64, 42.814 s and 43.130 s on Arm64. These are single paired runs with alternating order and fresh output directories. Timing noise and cache effects preclude a precise overhead estimate. The search ran separately.

After the correction the total sizes of published files fell by 32 bytes per architecture. The Linux VM ran the x86-64 images directly and Arm64 images under QEMU. All 64 agreed with the corresponding Psi run on exit status, stdout and stderr with closed stdin. Differential agreement leaves shared errors possible.

## How to reproduce a comparison

Build the instrumented compiler in an isolated checkout. The default compiler omits capture and the encoder dependencies here. Only the test executable contains the search. The separate `dag-profile` feature is unnecessary.

```sh
timeout 1200 mbx build -p omega -p selected-instructions-to-selected-instructions --features selected-instructions-to-selected-instructions/dag-bytes < /dev/null
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
manifest=samples/programs/arithmetic/dot_product/build.omg
timeout 120 target/debug/omega build --target linux_x86_64 --build-dir target/x64-probe "$manifest" < /dev/null 2>target/x64.trace &&
timeout 120 target/debug/omega build --target linux_arm64 --build-dir target/arm-probe "$manifest" < /dev/null 2>target/arm.trace &&
export OMEGA_DAG_TRACES="$PWD/target/x64.trace:$PWD/target/arm.trace" &&
timeout 600 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::compare_production_traces -- --nocapture < /dev/null
```

Without a path list the test reads the two compressed Linux captures in
the [dot product fixture directory](../../../tests/fixtures/byte_oracle/positive/dot_product/).
Every trace requires a `DAGBYTES5` roster. The default pair also checks
proof lineage, visit rosters, retained calls, sealed Psi and final operands.
The test limits decompressed inputs to 16 MiB per fixture.

To refresh the pair, build with `mbx build --release -p omega -p native-compiler --features dag-bytes`
and set `OMEGA_DAG_COVERAGE=1 OMEGA_DAG_PSI=1 OMEGA_DAG_CALLS=1 OMEGA_DAG_INVOCATIONS=1 OMEGA_DAG_FINAL_OPERANDS=1`
in the environment for both builds above. Use the release binary. In both
Builds, call `builder.optimizations.disable(Optimization::SelectedAcyclicCallInlining)`
and `builder.optimizations.disable(Optimization::SelectedPackedVectorPromotion)`
after selecting the other rules. Either pass can inline calls. This fixture checks
that every sealed call remains independently identifiable in the final plan.
Check the two raw traces together
with `OMEGA_DAG_REQUIRE_LINEAGE=1 OMEGA_DAG_REQUIRE_CALLS=1 OMEGA_DAG_REQUIRE_MINIMA=1`.
Use `gzip -n -9 -c` on each complete trace to produce `linux_arm64.trace.gz`
and `linux_x86_64.trace.gz`. Review changes to the measured populations
before updating the test and qualification expectations.

Each capture contains 85 regions and four exact arithmetic inputs.
The x86-64 capture exercises two indexed proof transports. The Arm64
capture has none. Each has 26 function visits and 29 bound calls.
The sealed invocation inventory also records three opaque boundary
targets per architecture. Their external behavior is outside this check.

For custom inputs supply uncompressed paths. Use a fresh build directory and stderr file for each target and manifest. Only replay complete, successful builds. Record every failed or timed out input separately. The path list uses the host separator, which is a semicolon on Windows. The reader rejects empty traces, unknown versions, malformed records and missing architectures. Treat the traces as trusted measurement inputs from the same compiler revision. The reference search verifies the cover and cost, and trusts the legal candidates and prices in the capture.

Set `OMEGA_DAG_ENFORCE=1` for qualification. Each architecture needs at least one million distinct captured graphs, 99% coverage, 99.7% optimal selections among solved cases and no more than 0.1% excess bytes. Both unique and visit-weighted scores must pass, for proposals and for certified regions. Invalid comparisons fail even without enforcement. Qualification also requires an independent corpus manifest check for missing builds and semantic tests. A trace alone cannot count a build that never started.

## What the numbers mean

[Capture](../bytes/byte_capture.rs) records one line per visited pure region. It takes the real root list, merged classes, alternatives that pass the emitter's constraint and live-unit checks, scheduled choices, original rows and retained rows. It skips the diagnostic joined-block replay. A winning lookback crosses region boundaries and counts as uncaptured. Early exits, including regions without live outputs, also cost coverage.

[Pricing](../bytes/byte_cost/byte_cost.rs) calls the target encoders with a distinct low destination register, low source registers and one view per distinct operand. A repeated input uses the same view twice. These are per-instruction bindings. There is no globally allocated register assignment in this model. An unknown encoding even on an unused reachable alternative prevents certification. The model excludes spills, physical coalescing, branch layout and other downstream effects.

[Replay](../bytes/byte_replay/byte_replay.rs) groups by the complete serialized graph separately per architecture. It renumbers classes in first-use order from ordered roots, normalizes external register numbers and sorts alternatives by opcode and parameters. Constants, operand order, sharing, output multiplicity and alternative costs survive. Equal-shaped choices retain insertion order. Permuting roots or tied alternatives can therefore produce separate keys. This definition does not establish arbitrary graph isomorphism. Each visit is a static compilation observation. Unique scores take the worst visit and require all visits of the key to be scorable.

The [oracle](../bytes/byte_oracle.rs) checks for cycles and searches combinations of alternatives on demand, charging every reachable class once. It bounds a partial solution by the minimum individual costs of outstanding demands. A second traversal validates the returned witness and the production choices. The search has a 100,000-step budget per problem. [Reporting](../bytes/byte_report.rs) keeps unknowns and limits visible and charges each uncaptured visit as a separate unknown graph in the unique coverage denominator.

| Output | Question |
| --- | --- |
| `proposal` | How close is the extractor's chosen cover to the independent minimum over the supplied candidates, before assigning outputs? |
| `relaxed` | How close are retained bytes to a lower bound that includes copies for external and repeated outputs and the original sequence as an alternative? The fallback cost is part of this decision's key. |
| `region` | Was that bound attained by the original or retained sequence? Only those decisions have a witnessed minimum. Others are reported as `placement_unproved`. |
| `retained` | How many rows of the trace have comparable input and output sequences and how many rewrites grew? Byte totals here include every comparable region, even without a graph. |

Each `DAGBYTES5` record has the form `DAGBYTES5 architecture visit block start width origins witness outcome input_bytes retained_bytes choices/cutoffs roots classes`. A question mark marks unknown cost. Choices are zero-based positions, a dash means unused and an exclamation mark means the proposed plan used an ineligible alternative. An uncaptured region has the single field `uncaptured` after the two costs. Roots and choices are comma-separated. Classes use a vertical bar, alternatives a semicolon. Each alternative has the form `opcode~latency@bytes,child,...`. The latency annotation uses the standard target table and never drives the byte search.

A `latency_tradeoff` proposal has lower summed latency than the reported byte witness. Other more expensive proposals are `selection_gap`. Region records identify retained originals, larger rewrites and remaining rewrite gaps. A lower bound alone cannot establish that an alternative schedule is legal. Missing patterns, lost facts and register-allocation regressions outside this region require separate evidence.

### Replay visit calls

With all three capture options above, set `OMEGA_DAG_REQUIRE_VISITS=1`
when replaying. Each DAGPASS2 must have its own call and contract roster,
even when empty. The replay matches call instructions in traversal order,
pairs contracts by instruction ID and checks direct targets or indirect
contract IDs. A selected indirect target omits the callee value. The reader
can check its spelling in the contract but cannot verify its identity.

Replay also requires the initial and final DAGFUNC1, DAGABI1, DAGCALL1
and DAGCONTRACT1 snapshots. Each function roster precedes its instructions
and ends with its ABI row. Check instruction IDs, traversal order, body or
terminator location and the complete ordered operation list. Match each
call to its contract. A call's owner must occur in its provenance. Rewrites
can add other operations, so membership alone cannot prove identity.

For each visit, find the enclosing call in the input snapshot. Follow each
inline step through its direct machine target and the indicated operation
in that machine. A copied call consumes its parent. Reject duplicate paths
and retained prefixes in a single function. Compare the six fields from
source through effect with the input contract at the end of that path.
Replay stores a domain-separated digest of their exact bytes, including
argument order and multiplicity. At the last visit require the output
snapshot to retain each path, payload, call position and contract index.
Instruction IDs can differ between observations.

This detects a one-sided substitution even when two calls share a target
and placements. It assumes the input snapshot as a reference and cannot
authenticate coordinated changes to multiple records. It does not prove
that every removed call could be inlined, identify each reaching scalar
definition or establish bounds on incoming values. Keep the sealed summary
check and instruction correspondence counts separate.

### Check stack slots before inline cleanup

The test inliner and a `dag-bytes` build with `OMEGA_DAG_CALLS=1` check
each expansion before block cleanup. The verifier saves the caller's
original outgoing slot accesses and private storage prefix. It matches
incoming frame operations by parameter index and ABI byte range, checks
that each access fits, and requires one store of the same width and offset
for every incoming load. It compares the caller's rewritten operations with
the original instructions. The cloned callee must use the corresponding
new local slot with the same instruction kind, displacement within the
argument, constraints, implicit effects and remapped register operands.
Callee locals are checked again when the enclosing body is copied.
The verifier checks the local slot declarations and counts accesses to
detect extra uses of these private slots.

A successful check with at least one access emits `DAGFRAME1` with
caller machine, enclosing operation, callee machine, outgoing slot count,
incoming access count, callee local count and total checked access count.
The counts describe the in-memory comparison. They cannot establish the
same facts offline. They grant no credit for later rewrites or missing
incoming loads in the final operand audit.

### Check private scalar slots after inlining

With sealed inputs, visit contracts and final operands enabled, the x86
audit can check an omitted function's scalar stack arguments after the
body liveness check succeeds. It follows direct calls back through omitted
callers to each surviving root operation. Each path needs a distinct
transfer in both selected streams. The audit compares the original
argument placement, type and value with the private store and the formal
index and value with the load. It checks slot size, alignment and offset,
the scratch definition, any unused adjacent addresses and narrow signed
extension. All paths to the store must define the merged input. The
immediate sources of the copies must agree across snapshots even when
registers and instructions are renumbered.

The `DAG inline scalar stack` line counts original formals and matched
pairs of transfers. This check covers 8-, 16- and 32-bit integer arguments
copied into a block parameter with a private store and load in one block.
It establishes transport from the recorded argument. It does not establish
the computation of that argument or verify later machine encoding.
Ambiguous roots, missing private slots and unsupported shapes fail the
strict audit. An eliminated pointer needs separate evidence. Old captures
without private store geometry cannot qualify this case.

### Check an eliminated pointer slot

An omitted callee can receive a borrowed pointer on the stack and pass
it on in a register. Cleanup can remove both private slot accesses.
For x86 calls with sealed Psi, the final operand audit follows each
original caller back to a surviving incoming stack load. It follows
the borrowed parameter forward through a unique direct call at each
omitted function until it reaches a surviving call. At each step the
audit checks the invocation position, callee, whole place, access,
type and ABI placement. It checks the resulting path against both
the visit and the published call.

For each path, walk the selected call operand back to that entry load.
Every intermediate register must have one dominating copy, one use,
the enclosing operation and the expected local place. Two paths cannot
claim the same operand. The `DAG inline stack pointers` line counts
original stack formals, pairs of matching paths and register copy links
per pair, counting each link once across the two observations.

This check covers forwarding through integer argument registers to a
unit call. It refuses ambiguous forwarding, projections, missing links
and unsupported origins. It proves transport to the selected operand.
Pointee contents, effects of the called function and allocation to
physical registers require independent checks.

### Check complete visits

For a full pass, replay checks opcode, ordered uses and definitions,
declarations, and ordered operation, value and obligation references. The
terminators determine block groups. The pass does not carry numeric selected
block IDs or terminator source IDs. A bypass contributes to separate counts
and checks the site and operation roster without claiming operand evidence.

On full ARM64 visits the reader also compares each direct call's scalar
placements and structural destinations to its ordered placement list.
Each explicit register argument, including an indirect pointer passed in a
register, must use the recorded lane in a matching fixed view. The reader
compares arguments in declaration order and inputs in register order,
with the integer bank first. Each bank requires distinct, untied inputs
without early clobbers.
Direct-only plans can use X9 through X15. The reader reports integer
views, vector lanes and private X8 or X19 inputs separately. The hidden X8 result
pointer follows both explicit argument banks, before any X19 owner.

For a scalar passed directly in one ARM64 register, replay also compares
the visit register's declared source value and full scalar type with its
contract argument. The declaration must name the sole writer. Count
edge definitions too and require the write before the call in the same
block. The check runs on every full visit, even without a priced region.
It covers single-register arguments in both banks. Split arguments,
structural fragments, indirect pointers, stack and private inputs receive
no scalar identity credit.

This check uses the argument's original inline namespace. It does not
establish what value the writer read. A pass that reuses another value's
register before a visit can prevent certification, even when the words
are equal. The final selected snapshot may also reuse a register after
a visit. Verify such reuse separately before inferring continuity.

This checks consistency within the capture. It does not derive the ABI
plan, validate stack contents, establish vector width or prove the role
of a private input. Indirect calls, x86-64 and bypasses get no credit
for this comparison. Effects, argument bounds and proofs named by the
references need separate evidence. These counts never change the
correspondence verdict.

### Checking literal bytes in a published library

An image address may still name the right operation after a change to
the literal pool or its displacement. Supply one direct x86-64 Mach-O
dylib and its matching capture to the offline test. For example, after
capturing with coverage, Psi, call, invocation and final operand evidence,
run

```sh
OMEGA_DAG_TRACES=/tmp/selection.trace OMEGA_DAG_MACHO_IMAGE=/tmp/output.dylib \
OMEGA_DAG_COVERAGE=1 OMEGA_DAG_CALLS=1 OMEGA_DAG_PSI_ENTRIES=1 \
timeout 300 mbx test -p selected-instructions-to-selected-instructions \
  --features dag-bytes --lib aegraph::byte_replay::compare_production_traces \
  -- --nocapture < /dev/null
```

The image option requires sealed invocation, visit and final operand
checks. For each recorded image address, recover the literal from the
owning machine and place in Psi. Supported payloads are nonempty byte
sequences and fixed arrays of local unsigned 8, 16, 32 or 64-bit constants.
The test independently decodes instructions from the start of a single
read-only executable text section through the start of its trailing pool.
Only RIP-relative 64-bit LEAs may reference the pool in this domain.
Ambiguous payload prefixes, unknown producers and unsupported layouts fail.

`DAG image literals` reports selected addresses, decoded references,
distinct stored payloads, payload bytes excluding padding and addresses in
ordered runs. Each payload needs at least as many references as selections.
Rematerialization can raise the count. Consecutive selections must match a
unique consecutive sequence of LEAs with distinct destination registers.
For each payload the test requires one consumer shape. For indexed
loads it checks the selected base operand and element width, then decodes
the load base, displacement and scale. It recognizes a direct load, a
stack reload or a biased and sign-extended index. A byte load requires
a matching unsigned bound and a forward branch past the load. For a
borrowed byte sequence it compares the length with Psi and checks the
pointer store, adjacent length store and resulting stack address.
Each live count must match the selections for that payload. Only a
full overwrite before use earns an extra reference in `overwritten`.

For 32-bit array elements the index must come from a signed extension
of an addition. Check the bias against the Psi constant and follow
the result through an optional adjacent stack spill and reload. For
64-bit elements require a low-bit mask of one to seven bits. Follow
direct predecessors to a single mask writer and compare its input
load's offset and scale with the selection. Bind the selected copies
or incoming stack slot to the first structural argument and the first
unsigned word parameter. Require a whole Psi record and a field path
ending in a runtime index into a fixed array of unsigned 64-bit words.
Derive the field offset from preceding scalar, array and record sizes
with natural alignment. Reject unsupported layouts, including erased
fields and explicit field storage along that prefix. The Psi operation
must use the recorded constant and source, allowing a checked equivalent
source through block parameters.

For these masked loads the verifier admits integer scalar arguments
followed by the record pointer under the System V convention. Starting
at the fixed frame, propagate the original pointer and index through
copies and spill slots. Retain only facts common to every path to the
load, including loop returns. Require both decoded address operands to
match. The `masked_sources` count reports checked source addresses.
Each masked source also requires a guarded update. Match the selected
comparison, arithmetic operands and store references to a Psi store
through the same place, field and index. Its block must have a single
predecessor and run on the true edge of the comparison. Admit a unit
decrement above zero or a wrapping unit increment below the mask.
The selected trace omits some operation names, so check the actual
arithmetic and write using decoded instructions.

Use the fixed array size from Psi to check the whole field. For each
reachable memory write compare its signed displacement and decoded
width with the field's half-open byte range. Require exactly one
overlapping write, indexed at the field start. Reject unknown widths.
Exclude aligned word spills within the fixed stack frame. Comparing
displacements across other bases can reject unrelated writes. This
test cannot detect every alias through a computed base or index.

Check the unsigned comparison and branch, the skip destination, the unit step
and the full word store. Track the masked value to the comparison and
the original address operands to the write across all incoming paths.
Invalidate earlier mask facts at each new mask and store. The
`guarded_stores` count reports checked updates. This local check leaves
surrounding control flow, other aliases, callee effects and the initial
contents of mutable records outside its guarantee.

For signed indices the selected input must name a Psi subtraction with
both operand IDs in order. Follow the bias input backwards along direct
edges through register copies and fixed stack slots. Require a distinct
subtraction for every lookup, in load order, and trace the left operand
to a zero-extending indexed byte load. Pair live uses in code order
with selections for each payload. When both selected operands come
from byte loads, require distinct decoded loads even through copies.
For a right-hand block parameter, require `edges1` in the final
operand evidence. Check exactly two incoming copies, one
from a signed constant and one from a widened byte read. Compare their
value IDs with the Psi arguments for that parameter slot. Follow the
decoded operand to both producers. Check the unsigned branch to the
byte path, any secondary bounds branch to the fallback, the immediate,
the byte load and the two stores to the same stack slot. Require
separate constant and byte producers in subtraction order.

For joined byte differences, derive the row from Psi additions of
the stride to the initial offset. Require three unsigned 64-bit scalar
inputs and the first structural input as the byte descriptor. Check the
selected unsigned comparison against the Psi width and initial offset.
Follow each decoded path back to the System V frame and evaluate the
registers and spill slots forward. Check both byte addresses, the
primary comparison and, for later rows, both possible indices (zero or
row minus width) and the comparison with the descriptor length. Require
all branch outcomes, even when input constraints may make some paths
infeasible. The verifier rejects unsupported instructions and prefixes
outside its fixed frame model (up to 4096 bytes, 256 instructions per
path and 128 paths per load).

For direct byte differences, bind both widened Psi reads to the
first descriptor and check the associated lengths. For three scalar
inputs, check row plus width against the current row on each path.
For five or eight scalar inputs, follow the entry edge into the loop.
Represent each index by its distinct unsigned scalar terms and a unit
increment. Check both decoded addresses against those sums, including
the descriptor supplied after the scalars in a register or stack slot.
The loop prefix must reach both loads within 256 instructions of the
frame allocation. Require the unsigned loop guard to compare the next
cursor with the limit. An equivalent register copy can supply either
operand. For each loop, check the Psi initial arguments and all
incoming transfers. The three rows and limit must retain their values
and the cursor must advance by exactly one. Trace forwarded parameters
through intermediate blocks.

For the decoded loop, identify every direct path back to the header.
Start with the entry register and spill facts. At each return to the
header, express the next cursor as the new current cursor and discard
stale cursor values. At joins, retain only facts shared by every path.
Continue until no fact changes, then use the surviving values to check
the loop guard and both byte addresses. Reuse the result for all
differences with the same header and entry state. The report counts
verified differences under `checked_loop_invariants`. This establishes
address inputs under the calling convention and spill assumptions below.
It does not prove iteration counts, output stores or call effects.

A jump immediately after another jump contributes no path if neither
a direct branch nor a call enters it. The comparison assumes System V
register preservation and private spill slots across calls. It checks
explicit stack-relative writes, including partial overlaps. It does
not establish stack non-aliasing, external entries, all bounds checks,
the complete Psi control flow or the effects of stores through aliases.

For consecutive byte-array addresses, follow selected copies to a guard
and two byte loads, or count stack views with matching constant lengths.
From the end of the decoded address run, follow direct branches through
joins and backedges. Any write to an alias kills that pointer, and a
call kills all tracked registers on return. Reject branches into the
middle of a checked sequence. Each loop needs the same unsigned bound
as the array length and both loads must use the guarded index. Each
view needs adjacent pointer and length slots and the original stack
base. Unsupported consumer shapes fail.

The `indexed`, `descriptors`, `loops` and `views` totals count selected
addresses. One view address can supply several constructions. The
comparison covers local instruction shapes and direct paths from the
group. It does not establish entry from outside the group, the values
of arbitrary indices, subsequent stack contents, the origin of every
physical register or trace-to-image build identity. It does not change
the semantic correspondence totals.

### Final call operands

Set `OMEGA_DAG_REQUIRE_FINAL_OPERANDS=1` with
`OMEGA_DAG_REQUIRE_VISITS=1` on replay. Require one final operand
stream for every output function. Compare the selected call records
and declarations against that stream. For direct ARM64 and System V
x86-64 calls compare the scalar register arguments with the last visit
of the same machine. A visit with calls requires an operand stream.
The call checks first establish the traversal position, inline path,
argument order, placements and types. Check the declared producer at
each observation using its own operand inventory.

On x86-64, consume integer register operands in RDI, RSI, RDX, RCX, R8,
R9 order, including indirect pointers. Check each fixed view and reject
extra or missing operands. After those six registers, check consecutive
eight-byte stack slots and report scalar and structural counts separately.
For calls with stack scalars or borrowed pointers, check the outgoing stores at both the visit
and publication. Reconstruct the expected store suffix in argument order
from the contract, including calls with only pointer stores.
The opcode records the outgoing slot identity and appends
`#offset:size:alignment` from the selected function’s slot table.
Require the correct operation, argument index, role, byte offset, store
width, declared type, scalar identity and scratch writer. A remaining
frame address must match the same slot and source. The scalar's unique
writer must precede the store or dominate it across blocks.

The `stack_scalars` count covers these selected stores. Match each
published direct scalar stack argument to the callee by machine, parameter
index, type and placement. Check every declared scalar stack formal at
visits and publication, including functions without a retained direct
caller. Require a unique entry load of the expected width and offset,
matching instruction and value identities, and a single register writer.
For narrow signed integers, require an immediate sign extension with
exclusive use of the raw result. Older captures missing these opcodes
fail the check. The incoming report counts distinct formals separately
from matched call arguments, which can refer to the same formal.

For an indirect borrowed argument on the stack, check the eight-byte
pointer store, its unique reaching writer, the store scratch and the
callee's pointer load from the corresponding parameter slot. Check the
pointee size and alignment against the declared shape. Compare transport
place IDs across observations within each function. Caller and callee
place IDs belong to separate namespaces. Report incoming pointer formals
and matched pointer arguments separately from scalars.

For stack pointers, capture with `OMEGA_DAG_PSI=1` and
`OMEGA_DAG_INVOCATIONS=1` and replay with `OMEGA_DAG_REQUIRE_SEALED=1`.
The final operand audit requires the canonical Psi fingerprint to match
the sealed invocation inventory. It checks the direct call, borrow access,
whole-place argument, source operation and callee parameter against Psi.
Trace block parameters through every incoming edge and require a common
initializer. Follow whole shared leaf copies to their source, including
copies on loop back edges. Reject projected arguments, conflicting roots,
uninitialized cycles and missing evidence. The forwarded count covers
arguments whose Psi place differs from the transport root. The copy count
covers explicit copies at the argument home.

At the visit and at publication, require the pointer writer itself.
For the x86 integer convention with one word per argument, derive the
incoming index from the Psi scalar count and structural parameter order.
Check the entry copy's exact parameter, place and fixed register view
or the entry load's index, byte offset and width. For a local address,
match the structural operation, place, zero offset, size and alignment
against the call evidence. Compare the storage origins across stages
without assuming that virtual register numbers survive optimization.
Older traces that omit a required writer fail this check.

For plain shared copies, require the exact producer before its use in
the same block. Check the operations between the copy and the call or
outgoing edge. Allow the audited scalar computations and reads, fresh
scalar arrays and direct calls to storage-free scalar leaf functions.
Inspect every block of a leaf function, including its exits and cleanup.
On the transfer edge only the temporary itself may retire. Reject
unrecognized effects, suspensions and cross-block copy intervals.
The `intervening` count measures operations between explicit argument
copies and calls. It excludes the separate checks on loop transfers.

This establishes origin and the absence of intervening writes in those
Psi intervals. Native memory effects, physical address generation, frame
layout and machine encoding still require separate verification. The
retained-call gate continues to refuse x86 stack inputs.
This register audit does not cover Windows x64 or vector calling conventions.

An argument with a known literal at the visit requires the same
64-bit word at output. Follow at most 64 uniquely defined integer
registers through CopyI64 to a materialization. The immediate argument
writer must precede the call in its block. For each older writer in a
different block, require a body instruction. In the flow2 graph, the
immediate use must be reachable from entry and become unreachable
when the writer block is removed. Include edge definitions in the
uniqueness check. Among matched words, report chains crossing blocks
at the visit and chains first crossing at output separately.
Count changed source IDs, transport registers and scratch registers
separately and fail the final identity check even if their words match.
This comparison alone cannot establish the identity of equal-valued
operands, a proof transfer or the sign of an immediate spelling.

Set `OMEGA_DAG_REQUIRE_MINIMA=1` for a bounded replay. Both proposal
and certified region reports must cover a nonempty population with zero
uncaptured graphs, unsolved graphs, suboptimal choices or excess bytes.
This applies to every observed architecture and both weightings. The
million-key requirement of `OMEGA_DAG_ENFORCE` remains independent.

Set `OMEGA_DAG_REQUIRE_SHIFTS=1` to require a nonempty x86 shift
inventory and fail if the catalog audit skips even one observed shift.
This checks the captured shift family only.

### Check the caller bounds behind conditional regions

A selected parameter can carry a narrower range than its type. Test that
range against the captured Psi program and sealed invocation inventory.
Use the same single-program capture as [retained calls](#verify-retained-calls).
Run from the workspace root with the trace path set to your capture.

```sh
OMEGA_DAG_PSI_ENTRIES=1 OMEGA_DAG_COVERAGE=1 OMEGA_DAG_CALLS=1 OMEGA_DAG_TRACES=/tmp/omega-calls.trace timeout 360 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::compare_production_traces -- --nocapture < /dev/null
```

For each conditional region, repeat the correspondence check with only
the independently supported entry ranges. Count a region as supported
when these suffice. Set `OMEGA_DAG_REQUIRE_PSI_ENTRIES=1` to require at
least one conditional region in each capture and reject any unresolved
region in that population.

The checker binds the entry register to its unsigned Psi parameter by
position, value ID and type. For a range from zero through an inclusive
maximum, every sealed incoming call must supply a literal within the
range, an argument guarded by a single incoming true edge comparing
that value with a literal, or a parameter proved at all its own callers.
The checker compares direct call counts with Psi across the reached
machines and checks each call site and its ordered arguments. Roots,
cycles, forwarding paths beyond 32 parameters and unresolved targets
cannot establish a bound.

This check assumes the sealed reach inventory and the typed Psi program.
It establishes source values only. The region remains conditional in
the machine-word report until separate checks establish the values
through inlining and ABI transport, including any required extension.

### Verify retained calls

The inline copy audit misses arguments when selection keeps the call.
Build with `mbx build -p omega -p native-compiler --features dag-bytes`.
Capture a single application per trace with `OMEGA_DAG_COVERAGE=1 OMEGA_DAG_CALLS=1
OMEGA_DAG_INVOCATIONS=1 OMEGA_DAG_FINAL_OPERANDS=1 OMEGA_DAG_PSI=1`.
These traces contain the canonical Psi program, including its constants.
Treat them as program artifacts. Then run

```sh
OMEGA_DAG_REQUIRE_CALLS=1 OMEGA_DAG_TRACES=/tmp/omega-calls.trace timeout 360 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::compare_production_traces -- --nocapture < /dev/null
```

This enables the sealed, visit and final operand checks together.
The verifier decodes the captured Psi and compares its program fingerprint
with the execution record. It checks scalar call arguments against the
original operation or completion edge. For a single execution root, each sealed caller and site must appear once
in each selected snapshot. Check ordered scalar values, formal types,
placements and the complete direct forwarding table. Trace changed scalar
IDs through same-type representation views without landing obligations,
equal typed constants, or block parameters with one non-self input value
across every incoming edge. A self transfer alone cannot establish a value. Check ARM64 and
System V x86-64 register inputs at visits and publication. A provider call
also needs the boundary and candidate from its `DAGPROVIDER1` declaration.
A normalized foreign call needs a `DAGFOREIGN1` contract and the corresponding
opcode, operation and scalar register producers. Require the scalar and
structural slots to follow the Psi boundary signature in both snapshots.
The retained line counts
each site once, including boundary resolutions of opaque execution edges.

For each scalar argument, follow the actual single-input copies to their
first non-copy definition. Check unique writers, instruction order and
dominance across blocks. Count incoming transfers separately for block
parameters. A direct call must retain the same parameter or instruction
source as its last visit, or the same literal word. Check the source
against captured Psi even when both snapshots agree. A normalized
foreign scalar argument must reach its declared value. The check stops at
the first non-copy writer. It does not establish the semantics of a load
address or an opcode omitted by the capture.

For foreign structural arguments the admitted wrapper directly exports
a whole borrowed scalar from an entry parameter. Derive the indirect
descriptor register from the scalar and structural parameter order
under the System V x86-64 or Arm64 integer convention. Compare its ABI
placement with the incoming parameter view. Follow the selected argument
through the copy, address-word load at byte zero and descriptor copy
to that parameter. Require each writer to precede its use in the entry
block and carry the same Psi place. Only copies and address-word loads
may precede the export. Reject projections, extra operands, other
transports and unverified writers. The `foreign_pointers` count reports
argument slots per original plan, checked at each visit and publication.
This does not verify the referenced memory or the external implementation.

A retained normalized foreign call must also return the boundary's
declared integer result directly from a single block without cleanup.
At each visit and at publication, trace the wrapper's return register
back through every intervening copy to the unique call result. Check
writer identities, source value and scalar type against sealed Psi.
Relabeling every copy consistently must still fail if the original
result differs. Other return shapes need their own evidence. This
check covers selected registers before physical register allocation.

The Omega bridge checks typed site, target, provider and ordered value
rows with positive and mutated inputs. Raw trace decoding, substitution
proofs and the full snapshot comparison here run in Rust.

The check rejects inline paths, additional roots, indirect targets,
unverified suspension crossings and scalar arguments outside its register model.
It assumes the captured execution facts and provider declarations. It
cannot prove external behavior, physical register allocation, structural
argument contents or the provenance of the capture itself.

### Checking copy rewrites before installation

A cheaper schedule can still read the wrong input or drop a live result.
The Rust compiler [checks each proposed copy rewrite](../bytes/copy_validation.rs)
before committing IDs, including deletion and combined lookback proposals.
The original region must consist entirely of `CopyI64` and `MaterializeI64`.
Mixed regions follow their existing rules.

The check subtracts internal reads from the original function use census.
It evaluates both programs in order using input register identities and
64-bit literals. A live destination must receive exactly one matching
write. A reaching constant from a single definition can justify replacing
a read by that literal. The check refuses additional writes, effects and
reads of a local destination before its definition. On refusal the
optimizer discards the candidate. The index uses space proportional to
the original region and binary search per register access.

With Lean 4.36 on PATH, run the optimizer on selected x86-64 and Arm64
rows and check the actual results and alternative decisions independently.

```sh
OMEGA_DAG_REQUIRE_LEAN=copies timeout 360 mbx test -p selected-instructions-to-selected-instructions --lib aegraph::copy_validation < /dev/null
```

The compiler runs the Rust check without invoking Lean. The Lean theorems
cover register effects given accurate liveness and reaching facts. The
tests connect specific typed rows to that model. They do not prove the Rust
implementation, the census, target encoding or the Omega-written compiler.
Minimum writes in this model do not establish minimum bytes.

### Lean validation of scalar regions

An operand label cannot prove a rewrite reads the right value. The trace
verifier can ask Lean 4.36.0 to check the actual ordered reads and writes.
Put `lean` on PATH and set `OMEGA_DAG_TRACES` to indexed capture paths
separated by the host path separator. To retain a standalone proof, set
`OMEGA_DAG_LEAN_FILE` to a new file ending in `.lean`.

```sh
OMEGA_DAG_REQUIRE_LEAN=all timeout 360 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::compare_production_traces -- --nocapture < /dev/null
timeout 90 lean -DwarningAsError=true "$OMEGA_DAG_LEAN_FILE" < /dev/null
timeout 240 omega build --compare-tests source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/bridge/build.omg < /dev/null
```

`OMEGA_DAG_REQUIRE_LEAN=copies` selects regions whose original instructions
are scalar copies or 64-bit literal materializations. A replacement cannot
remove a region from this population. `all` also checks supported arithmetic
and fails on any inventoried region without a proof. Both modes require a
changed copy program and ordinary correspondence checks. Other switches,
including proof lineage and byte minima, remain independent.

[CopyKernel.lean](../bytes/byte_replay/correspondence/CopyKernel.lean) models a
register file as a function from register numbers to 64-bit words. It
resolves each output backwards through the two programs and checks the
union of written registers. It proves the following claims.

* `exact_decision` proves soundness and completeness of equality checking
  for every initial state when only original destinations may be hidden.
* `contextual` lifts equality to any continuation that ignores the hidden
  registers. The continuation may observe a proof predicate.
* `optimal` proves a lower bound on single-register writes for each
  accepted rewrite. Every retained destination must be distinct and
  change for some input. Kept programs receive only an equivalence proof.

[WordKernel.lean](../bytes/byte_replay/correspondence/WordKernel.lean) evaluates
scalar masks, extensions, AND, XOR, wrapping addition and multiplication,
and exact addition and subtraction. Each supported exact instruction emits
an event with its operation, obligation ID, fact digest and ordered input
words. The proof requires equal event sequences even for dead results.
It establishes preservation of those subjects under the supplied facts.
It does not establish the original facts or authorize a discharge.

The Rust adapter supplies the independently checked use census, known
input words and fresh scratch destinations. It hides original destinations
whose uses are all internal and fresh arithmetic temporaries beyond the
function inventory. Only parsed numbers enter fixed Lean expressions.
Identical statements share one check. Each distinct copy statement also
gets a negative check with an extra write to a fresh register. The Omega
bridge implements the reverse traversal for bounded typed copy and literal
inputs and tests native and Psi outcomes.

The proof assumes accurate trace decoding, the supplied premises and
the modeled instruction semantics. It does not verify either compiler,
the capture mechanism, the Omega implementation, native encodings, flags,
or byte and latency costs. The gate runs on explicit requests and adds
no work to ordinary builds.

### Replay execution summaries

With invocation capture enabled, set `OMEGA_DAG_REQUIRE_SEALED=1` on
replay to check each input stage. This option is independent of visit
replay. The reader checks chunk order and lengths, the BLAKE3 digest of
the entire execution record and the version 2 framing. It decodes each
canonical summary with the Psi declaration codec, checks root membership
and matches each projected invocation to its ordinal, site, target,
position, successor and ordered scalar arguments. The target label must
describe a hosted profile with the stage architecture.

Counts include each invocation once per scope. Two roots can reach the
same site. The unresolved column counts rows for which the execution
summary lacks a resolved target set. An opaque target supplies no evidence
of the absence of a call.

A matching digest establishes internal consistency. It cannot authenticate
the checked program or the target label. Replay does not recompute callable
reach from Psi, check argument bounds or verify the structural operands
omitted from the projection. This option adds no semantic or fact credit.
