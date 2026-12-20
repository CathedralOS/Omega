# Compiler-Verified Arena-Region Coloring for Phased Workspaces

**Status:** Settled — Layer 2 compiler `workspace` syntax/coloring rejected; library-only approach ratified in [collections.md](../../development/collections.md#phased-workspaces-and-backing-reuse)  
**Customer:** Zero-allocation, zero-page-fault streaming pipelines (`omega-prism` video/image codecs, ML inference graphs, compiler/IR phase arenas).

## 1. Problem

High-throughput systems pipelines in Omega—video and image decoders, audio/DSP graphs, and multi-pass compilers—avoid heap allocation and OS page-fault storms by taking a single caller-owned, pre-touched workspace buffer (`@mutable [u8]` or linear `Extent`) and reusing it across frames or jobs.

Inside a single frame or pass, intermediate buffers have **overlapping but non-LIFO lifetimes**:

- **Persistent across the pipeline:** e.g. decoded Y/U/V output planes (`planes`).
- **Phase 1 only (Entropy / Tile Decode):** e.g. motion-vector grids, coefficient scratch, neighbor context (`tile_grids`, `dead_tail`).
- **Phase 2 only (In-Loop Filtering / CDEF):** e.g. a 2-superblock-row ping-pong ring (`cdef_ring`) that reads `planes` while `tile_grids` is already dead.
- **Phase 3 only (Loop Restoration / Output Pack):** e.g. Wiener/SGR line buffers (`lr_scratch`) that reuse `cdef_ring`'s backing once CDEF finishes.

Today, an Omega author has three unsatisfactory options:

1. **Monotonic bump allocation** ([collections.md](../../development/collections.md#monotonic-allocation-and-return)): Simple and checked, but releasing a retired region never rewinds the cursor while `planes` is still live. Peak workspace size is the **sum** of all regions instead of the **maximum live cut**.
2. **Activation storage** ([activation_storage.md](../../spec/resources/activation_storage.md)): Requires a static compile-time byte bound on the stack and enforces strict LIFO release order. Runtime-dimensioned workspaces (e.g., 5–40 MiB sized from frame `width * height`) cannot live on the stack and do not release in LIFO order.
3. **Manual `[u8]` offset aliasing:** Works today with zero runtime overhead, and delivered large measured memory reductions in `omega-prism`:
   - **AV1 1080p 8-bit still/frame workspace:** `35.4 MB → 5.16 MB` (`6.86×` reduction; 720p decode also sped up to `1.12×` faster than `libdav1d` NEON assembly because the 2-SB-row CDEF ping-pong ring stayed L2-resident with `0` page faults).
   - **HEVC 720p / 4K still workspace:** `4.44 MB → 2.31 MB` (720p) and `39.95 MB → 20.77 MB` (4K) via in-place decode and per-plane SAO scratch aliasing.
   - **JPEG 2000 512×512 workspace:** `6.72 MB → 3.46 MB` (`1.94×` reduction, `0` page faults).

   However, manual offset aliasing forces the author to hand-maintain raw `u64` offsets (`dead_tail_at`, `cdef_end <= grids_end`), duplicate sizing formulas between `probe()` and `decode()`, and manually prove non-overlap across every phase transition. A single misplaced offset silently corrupts live data or breaks downstream bounds proofs.

## 2. Why Omega Is Uniquely Positioned for This

In general-purpose languages with arbitrary pointer aliasing, automatic static arena-region coloring is undecidable or unsound without runtime tracking. Omega already has the exact ingredients needed to make it sound and zero-overhead:

1. **Explicit state-machine DAGs:** Omega programs lower to closed control-flow graphs with explicit state transitions and checked termination.
2. **Exact linear ownership & move/retire points:** The lowered-form checker (`03_check`) already tracks every linear resource's creation, field-level loans, and consumption point on every reachable path.
3. **Existing `max`-over-branches / `+`-over-simultaneous-live algebra:** [Provisioned storage](../../spec/resources/storage.md#stack-demand-and-backing) already uses this exact liveness-to-storage algebra for activation frames and stack spill slots—just restricted to fixed-size stack locals.

Arena-region coloring is the natural generalization of register/stack-slot coloring from fixed-size activation frames to **caller-supplied, runtime-dimensioned phased workspaces**.

## 3. Two-Layer Architecture

We separate what works **today** in ordinary checked Omega (Layer 1) from the long-term **compiler-verified** mechanism (Layer 2).

### Layer 1: Library `PhaseArena` (No Compiler Changes)

An ordinary checked package (prototyped in `omega-prism`'s `frame/arena.omg`) provides:

- **Linear watermark/phase tokens (`PhaseMark`):** Captures the current aligned cursor offset before entering a transient phase and **must** be retired (`retire(arena, mark)`) before the phase exits, rewinding the cursor to reclaim transient backing while keeping earlier persistent regions live.
- **Disjoint aligned region spans (`RegionSpan`):** Stores `(offset, len)` with `ensures` contracts proving 64-byte alignment, non-overlap with prior cursor positions, and `offset + len <= arena.capacity`.
- **Declarative `max_cut` planner helpers:** Computes `persistent + max(phase_1, phase_2, ...)` once so `probe()` and `decode()` share one exact formula.

**What Layer 1 solves:** Eliminates raw `u64` offset math for nested/sequential phases, enforces zero-overhead 64-byte alignment, and makes use-after-retire impossible for stack-structured phase overlays.

**What Layer 1 cannot solve alone:**
- Arbitrary **non-LIFO** interference graphs where Region A overlaps Region B, Region B overlaps Region C, and Region A does *not* overlap Region C (a 3-node path graph, where A and C can share backing while B stays live across the handoff).
- Automatic **symbolic `workspace_bytes(...)` synthesis** directly from the state machine's actual region claims, eliminating any possibility of drift between `probe()` and `run()`.

### Layer 2: Compiler-Verified DAG Region Coloring (Post-Port Target)

In Layer 2, a caller supplies one backing `Extent` (or `@mutable [u8]`) sized by a compiler-synthesized (or compiler-checked) high-water formula, and the state machine claims and retires **typed linear region handles** directly:

```omega
// Illustrative Layer 2 sketch (exact syntax subject to owner ruling):
workspace Av1FrameWorkspace(width: u64, height: u64, superblock_mode_info_stride: u64) {
    region output_planes:           [u8; plane_bytes(width, height)]                               align 64;
    region tile_mode_info_grids:    [u8; grid_bytes(width, height, superblock_mode_info_stride)]   align 64;
    region cdef_ping_pong_ring:     [u8; cdef_ring_bytes(width)]                                   align 64;
    region loop_restoration_lines:  [u8; loop_restoration_line_bytes(width)]                       align 64;
}
```

Given a machine whose states claim and retire these linear region tokens:

1. **Liveness extraction (in `03_check`):** Because each region token is linear, the checker already knows the exact set of states/edges where each region is live (`claim` → `retire`).
2. **Interference graph construction:** Two regions `R_i` and `R_j` interfere iff there exists any reachable program point where both tokens are simultaneously live (or a loan derived from one is live while the other is claimed).
3. **Weighted interval / offset coloring (strip packing):**
   - For static sizes, solve exact offline dynamic-storage allocation (or deterministic greedy-by-size-descending first-fit, which is optimal for trees/series-parallel DAGs and near-optimal for general pipelines).
   - For **symbolic runtime sizes** (e.g., `plane_bytes(w, h)`, `grid_bytes(w, h)`), partition regions into liveness-disjoint overlay groups (e.g., `persistent` + `max(phase_A, phase_B)`), emitting closed-form symbolic offset expressions and a single `workspace_bytes(w, h, ...)` formula.
4. **Checked realization & conservation:**
   - Every `claim` lowers to a zero-cost pointer/offset projection (`base + offset_i`), checked once against the workspace's entry precondition `backing.length >= workspace_bytes(...)`.
   - Zero per-access bounds checks or runtime allocator metadata inside inner loops.
   - Because `retire` consumes the linear token (and requires all loans derived from it to have ended), **use-after-retire and aliasing corruption are statically impossible**.
   - At machine exit, all regions are retired and the caller regains full custody of the backing `Extent` under [backing conservation](../../spec/resources/memory.md#conservation-and-loans).

## 4. Interaction with Existing Spec Contracts

| Spec Contract | Relationship |
| --- | --- |
| [Allocation strategies](../../development/collections.md#allocation-strategies-and-dense-collections) | Preserved: general-purpose allocators (bump, slab, pool, heap) remain ordinary library packages. Workspace coloring only applies to closed, statically-analyzed phased workspaces backed by caller-supplied storage. |
| [Provisioned storage](../../spec/resources/storage.md) | Extends the existing `max`-over-disjoint-lifetimes / `+`-over-simultaneous-live algebra from activation stacks to caller-supplied runtime-dimensioned backing. |
| [Runtime-sized activation storage](../../spec/resources/activation_storage.md) | Orthogonal: activation storage lives on the execution stack with a static WCSU bound and strict LIFO release. Phased workspaces live in caller-provided extents with runtime-dimensioned bounds and general DAG lifetimes. |
| [Core memory authority & conservation](../../spec/resources/memory.md) | Preserved: no new ambient authority is created. The caller still provides the backing `Extent` or slice; coloring is a checked zero-copy decomposition and recomposition of that existing authority. |

## 5. Settled Ruling

Owner ruling (2026-12-11, recorded in [collections.md](../../development/collections.md#phased-workspaces-and-backing-reuse)):

1. **Keep phased workspaces strictly in libraries (Layer 1):** Do not add `workspace`/`region` keywords or a compiler region-coloring pass. Ordinary checked sub-slicing/views over a caller-supplied `@mutable [u8]` or linear `Extent`, a checked library `PhaseArena` with shared `max_cut` sizing helpers, and exact separated `Extent` split/merge for non-LIFO slot handoffs already satisfy the customer with zero compiler complexity.
2. **Layer 2 retained as historical reference only:** Reopen only if a concrete customer later demonstrates an irreducible gap that ordinary checked slicing, `PhaseArena`, and linear `Extent` split/merge cannot express.
