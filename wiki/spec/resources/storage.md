# Provisioned storage and stack demand

[Logical work](logical_work.md) | [Psi product](../terminal-psi/product.md)

## Concrete storage authority

Omega has no flat global memory-budget meter. Allocation and storage spend
concrete authority handed to the execution:

- individually sized extents or allocator capabilities;
- stacks and activation-stack pools sized from verified demand;
- static image and code storage admitted at installation; and
- qualified extents for pinned, shared, physical, DMA-visible, persistent, or
  other provider-defined memory.

Multiple heaps are multiple allocator or extent values. Components receive
bounded child authority instead of ambient global allocation. Externally
retained storage follows ordinary claims and custody. Spatial provision may
belong to an installation profile without becoming API/ABI identity unless the
API promises it.

Application entries have no privileged storage class: their state lives in
stack-local data, static data, or allocated storage obtained via explicit
capabilities. Stack-local state counts toward checked WCSU; static placement
keeps its installation, lifetime, and access obligations without ambient
mutable access. Installed entry contracts may supply values or borrows only by
establishing their actual backing and custody. Neither `main`, data
qualification, nor an unprovided mutable parameter triggers automatic zeroed
context allocation. See
[entry roots](../build/entry_roots.md#entry-shape-and-arrival-bridge).

## Stack demand and backing

Worst-case stack usage (WCSU) bounds a closed activation using its final
validated physical frame extent (including spills), not an
allocation-independent source estimate, bound to that exact physical
realization. Provisioning separately establishes usable backing. Runtime tail
recursion lowers to iteration without accumulating frames.

For task activations, the
[provider's backing contract](../build/task_runtime.md#backing-guarantee)
guarantees the selected [storage plan](../build/task_runtime.md#storage-plans):
retained backing throughout execution and parking, and execution backing
whenever running. WCSU bounds each stack-backed execution domain alongside
retained and transition demand. Reservation and physical commitment stay
provider policies beneath that guarantee; deferred commitment cannot add an
unaccounted stack-exhaustion outcome.

Source machine nesting controls visibility, not a storage-allocation tree: one
machine need not equal one physical frame, and nested helpers need not share
their caller's frame. Frame reuse, inlining, and fusion must preserve live
backing and completion obligations; tail position alone cannot reclaim storage
borrowed by the callee. Account the chosen realization, never a source-keyword
estimate. Replacing states with nested machines never permits frame growth
around runtime cycles.

Retain and replay exact code-positioned evidence for frames, temporaries,
argument/shadow areas, return addresses, and calls, deriving local and
caller-live peaks from instructions. Sequential callees combine by maximum;
nested calls add live caller frontier to callee demand. Admitted opaque foreign
leaves add live caller frontier to admitted bytes, keeping selected-plan
identity, semantic requirement, admission coordinates, and a strong
contribution commitment. Numeric alignment without demonstrated call placement
and padding proves nothing.

Mutually exclusive branches combine by maximum. Reconstruction validates every
reachable prefix, branch, return/crash leaf, and stack mutation. Shared cleanup
suffixes require the complete incoming frontier and edge roster, replayed per
admitted path rather than once as if all paths ran together. Source attribution
alone cannot prove control-flow relations invisible to the object replayer; the
canonical semantic subject and verified lowering correspondence remain
required.

A runtime-sized activation claim contributes its authored bound, never its
committed extent: simultaneously live claim bounds add with alignment, mutually
exclusive branches take the maximum, and an unbounded claim leaves demand open
and rejects because no WCSU exists. See
[runtime-sized activation storage](activation_storage.md).

Native body-demand theorems exclude external entry adapters and architectural
arrival state. Root admission joins them to the context-indexed entry
realization in [entry-stack composition](entry_stacks.md). Body demand applies
only to the Body epoch's execution domain; arrival and adapter epochs keep
their own domains and nesting allowances. Changing a strong premise changes
bound identity even when numeric totals match.

That join is not a final stack plan, provisioned lease, or admission receipt.
Installation must establish backing and ceilings before execution; compiler
spill accesses add no author-visible crash causes.

### Compiler-owned stack accesses

Spill slots belong to the activation frame. Derive the final live physical
extent—including slot reuse, alignment, saved registers, and calling-plan
storage—rather than summing spill instructions or overlapping slots. Compose it
across the closed call chain and external-root context/nesting rules (including
checked or admitted same-stack providers), then compare against admitted
supply. Runtime non-tail recursion rejects; tail backedges accumulate no
frames. Termination measures supply neither frame sizing nor recursive stack
capacity, and spill realization adds no recursion-depth or per-call exhaustion
protocol.

Provisioning must establish access, alignment, valid backing, and lifetime via
the selected stack plan, lease, or external-entry contract, including across
suspension; byte counts alone are insufficient. Supply or establishment failure
surfaces as admission, installation, or activation failure, never a new source
`Trap`. Nested calls stay within the composed bound rather than adding an
exhaustion mechanism.

Within that contract, validated spill loads and stores cannot fault in the
language model. Target setup or stack probing may enforce the contract and must
charge its live overhead without dropping provenance, bounds, offsets,
alignment, lifetime, or frame replay. Wrong generated addresses or expired
backing are compiler defects, not permitted resource failures.

Demand binds optimization and allocation results, final frames, target/calling
rules, and the installed artifact; matching Terminal semantics alone cannot
reuse another realization's demand. Independently checked transitive identity
relations establish the join without needing a parallel hash field. Abstract
spill requirements and stack composition alone never establish physical
realization or provisioned backing.

## Program-local content roots

A content-bearing domain authorizes one exact entry requirement. Fresh local
lineage enters only at statically enumerable installed parameter positions
stating finite capacity per occurrence or constraining a constant family.
Ordinary calls pass an existing root; calling the requirement again never
resets the account. No extra provision declaration or data annotation grants
capacity.

[Content custody](measure.md#installed-introduction-schemas) defines
reconstructed introduction schemas, finite installed occurrence sets, and
cross-era aggregate accounting. A shared assembly cap is one parent root split
among children. Machine-lifetime caps persist across epochs and cannot be
recreated as fresh local authority.

## Capacity is not placement

A counted byte quantity tracks normalized requested size, alignment padding,
and allocator metadata against a proof-level natural residual in the `Bytes`
unit. Residual extents supply placement; counts do not. In bump allocation,
releasing a live extent restores no capacity until reset recomposes the
original backing. [Core memory](memory.md) and library
[allocation strategies](../../development/collections.md#allocation-strategies-and-dense-collections)
own that contract, and [bounded growth](bounded_growth.md) states when fixed
storage avoids allocation entirely.

Free-byte counts never prove a fragmented heap holds a contiguous placement.
Allocation stays fallible unless an exact free-extent or reservation theorem
proves fit. Keep capacity, placement, custody, and recomposition evidence
separate.
