# MARK III Milestone 12 Blueprint: Resources & Authority (Storage Authority, `access`/Atomics, `native_borrows`, `logical_work`)

**Builds on:** M5 (`10_m5_ownership_loans_lifetimes.md` — `[linear]`/`[copy]`, per-field NLL loans, reborrow lineage, `loan_origin_param`), M7 (`12_m7_traits_satisfies_boundaries.md` — `DECL_BOUNDARY`, `ProviderTable`), M8 (`13_m8_effects_and_process_exit.md` — `EffectTable`, `boundary_bit`, `boundary_parent_mask`), M9 (`14_m9_domains_and_cleanup.md` — `DECL_DOMAIN`, `DomainEntry`, `OP_ADMIT_DOMAIN`/`OP_STRIP_DOMAIN`), M10 (`15_m10_termination_and_ranking.md` — `TermTable`, SCC cycle detection), M11 (`16_m11_proof_kernel.md` — `INST_ERASED`, `OP_SQUASH_ELIM = 65`, `CHK_QUANTIFIER_FAIL = 62`).  
**Governing Spec:** `wiki/spec/resources/storage.md`, `wiki/spec/resources/authority.md`, `wiki/spec/resources/extents.md`, `wiki/spec/resources/allocation.md`, `wiki/spec/resources/access.md`, `wiki/spec/resources/native_borrows.md`, `wiki/spec/resources/logical_work.md`, `wiki/spec/language/concurrency.md`, `wiki/spec/terminal-psi/observations.md`.

---

## 1. Spec Rules Summary

### 1.1 Storage Authority, Linear `Extent`s, & WCSU
- **Spec:** `wiki/spec/resources/storage.md#concrete-storage-authority`, `#stack-demand-and-backing`, `#capacity-is-not-placement`; `wiki/spec/resources/authority.md#establishment-routes`, `#external-roots-and-issuance`; `wiki/spec/resources/extents.md#qualified-geometry`, `#conservation-and-loans`; `wiki/spec/resources/allocation.md`.
- **No ambient heap or global memory meter:** Storage consumes concrete authority values — ordinary `[linear]` `Extent { base: address; length: u64; }` qualified by core routed domains (`Extent::Granted`, `Extent::Vacant`, `Extent::Resident<P, T>`). Constructing equal `(base, length)` fields produces unqualified data, not authority; only an authorized establishment route (`Issuance::Only`, e.g., `ExtentRootProvider::grant` or installed entry parameter) may mint `Extent::Granted`.
- **Geometry & conservation:** Every `Extent in Granted` obeys `embed(base) + embed(length) <= address::Bound` (`extents.md#qualified-geometry`). Split/merge conserve exact half-open intervals (`parent content = separate(all child content)`): split consumes the parent and returns disjoint adjacent children; merge consumes adjacent children (`left.base + left.length == right.base`) and returns the union.
- **WCSU (Worst-Case Stack Usage):** Derived from the final validated physical frame extent (locals + spills + alignment + saved regs + call frontier). Sequential callees and mutually exclusive branches compose by `max`; nested non-tail calls compose as `caller_frontier + callee_wcsu`; runtime tail recursion (`OP_TAIL_CALL`) accumulates `0` frames.

### 1.2 Domain `access` Policies & Atomics
- **Spec:** `wiki/spec/resources/access.md#plans-and-admitted-supply`, `#access-rule-subjects`, `#projected-events`, `#atomic-compare-exchange-outcomes`; `wiki/spec/language/concurrency.md#atomic-operations`, `#orderings`, `#fences-and-participants`.
- **Domain `access` clause:** `domain T::D [requires ...] access Policy;` replaces retired `established by` / `read by` / `written by`. Every `AccessPolicy` explicitly selects `Issuance::Only { routes: [...] }` (zero-default = empty list, admitting nobody) or `Issuance::Unrestricted`; core provides `IssuedBy<R>` and `IssuedByAny<N, Routes>`. Optional `allow_readers` / `allow_writers` caller lists intersect across parent/child domains; omitted list = no caller restriction, explicit empty list = deny-all.
- **Atomic primitives (dedicated core types/requirements, shared `&` subject parameter):**
  - `AtomicLoad<T>`, `AtomicStore<T>`, `AtomicSwap<T>`, `AtomicCompareExchange<T>`, `AtomicCompareExchangeOnce<T>`, `AtomicTryExchange<T, Key>`, `AtomicTryExchangeOnce<T, Key>`, `AtomicFetchAdd<T>` (and `Sub`/`And`/`Or`/`Xor`), plus `Atomic::fence(ord: FenceOrdering)`.
  - **Canonical Omega orderings (explicit proof-static data; `concurrency.md#orderings`):**
    - `NoOrdering` (Relaxed), `Receive` (Acquire), `Publish` (Release), `ReceivePublish` (AcqRel), `GlobalOrder` (SeqCst). *(Conventional names are reference terms, not source spellings.)*
    - **Legality rules:**
      - Load: `NoOrdering | Receive | GlobalOrder` (reject `Publish`, `ReceivePublish`).
      - Store: `NoOrdering | Publish | GlobalOrder` (reject `Receive`, `ReceivePublish`).
      - Swap / Fetch RMW: all 5.
      - Compare-exchange: `success` allows all 5; `failure` allows `NoOrdering | Receive | GlobalOrder` AND `failure <= success` (specifically `Receive` requires `success ∈ {Receive, ReceivePublish, GlobalOrder}`; `GlobalOrder` requires `success == GlobalOrder`).
      - `Atomic::fence`: `FenceOrdering` is strictly `Receive | Publish | ReceivePublish`.
  - **Multiplicity & domain policy:** `AtomicLoad` and observing `AtomicCompareExchange[Once]` require `[copy]` `T`; `AtomicStore` rejects `[linear]` `T`; `AtomicSwap` and non-observing `AtomicTryExchange[Once]` conserve affine/linear custody. Canonical CAS outcome tags: `Mismatched = 0`, `Exchanged = 1`, `Uncommitted = 2` (for `Once`). Domain `access` allowlists apply: load needs read grant, store needs write grant, RMW needs both.

### 1.3 `native_borrows` (`{omega}/language/core/unsafe.omg`)
- **Spec:** `wiki/spec/resources/native_borrows.md#forming-a-borrow`, `#upgrading-an-existing-borrow`, `#build-admission-and-diagnostics`.
- **Three generic core operations (each has memberless boundary parent `Unsafe`):**
  - `|unsafe|::borrow_at::<T>(address: address) -> @T` — reach `RawMemoryRead`.
  - `|unsafe|::borrow_mutable_at::<T>(address: address) -> @mutable T` — reach `RawMemoryRead + RawMemoryWrite`.
  - `|unsafe|::upgrade_mutability::<T>(value: @T) -> @mutable T` — reach `BorrowMutabilityUpgrade`.
- **Fail-closed Build admission:** Every reachable child atom requires explicit `Build::enable_unsafe::<Atom>(build)` in the product Build AND admission in every dependency edge's reach ceiling along the path. `Build::enable_unsafe::<Unsafe>(build)` **rejects** (`Unsafe` is the memberless parent category); enabling one child grants no sibling; source `reaches` reports/bounds reach and never enables it. Unused unsafe ops in unreachable decls impose no opt-in.
- **Borrow & interpreter rules:** `borrow_at` / `borrow_mutable_at` produce caller-chosen result lifetimes (`loan_origin_param = 255`); Psi interpreter rejects execution paths invoking either address-to-borrow op. `upgrade_mutability` reborrows the input's storage for at most its remaining lifetime, suspends the input `@T` while active, preserves domain qualification, and invalidates value facts on writes.

### 1.4 `logical_work` (Schedule-1 Accounting)
- **Spec:** `wiki/spec/resources/logical_work.md#work-is-an-accounting-domain`, `#composition-and-charged-work`, `#restricted-certificates`, `#cycles-and-unavailable-bounds`; `wiki/spec/terminal-psi/observations.md#other-observation-domains`.
- **Schedule 1:** Charges `1` unit per executed non-erased Psi operation (`(inst.flags & INST_ERASED) == 0`) or taken control-flow edge (`ReturnUnit` charges 1 edge, 0 invented value ops; proof/erased ops charge 0).
- **Composition:** Sequential ops/calls = sum; mutually exclusive branches = `max`; crash/exit = reached path only; bounded cycle = `entry + bound * max_iter_work + exit` (well-founded ranking without a quantitative iteration bound yields `Unknown`, not a finite bound).
- **Static verdicts:** `Bounded(K)` / `Unknown(reason)` / `NoFiniteGuarantee(subject, cause)`.
- **Zero native runtime overhead:** Native execution contains **no** implicit work counter, budget, or suspension stub (`logical_work.md#work-is-an-accounting-domain`).

---

## 2. Data Structures (SoA, Fixed-Capacity, M4–M11-Aligned)

### 2.1 `arena/program.omg` & `build/providers.omg` Additions
- **Pre-seeded `TypeId`** (continuing after M11's `TY_RAT = 21`; bump first dynamic interned `TypeId` to `23`):
  ```omega
  public const TY_ADDRESS: u16 = 22; // Target address carrier `address` (size=8, align=8, COPY_COPY)
  ```
- **Pre-seeded `Unsafe` boundary bits in `EffectTable`** (continuing after M8's `BOUNDARY_BIT_PROCESS_EXIT = 1`; bump `next_boundary_bit` start to `8`):
  ```omega
  public const BOUNDARY_BIT_UNSAFE: u8         = 2; // Memberless parent `Unsafe` (mask 1 << 1 = 2)
  public const BOUNDARY_BIT_RAW_MEM_READ: u8   = 3; // `RawMemoryRead : Unsafe`   (mask 1 << 2 = 4)
  public const BOUNDARY_BIT_RAW_MEM_WRITE: u8  = 4; // `RawMemoryWrite : Unsafe`  (mask 1 << 3 = 8)
  public const BOUNDARY_BIT_BORROW_UPGRADE: u8 = 5; // `BorrowMutabilityUpgrade : Unsafe` (mask 1 << 4 = 16)
  public const BOUNDARY_BIT_NATIVE_LOAD: u8    = 6; // `NativeImageLoad : Unsafe` (mask 1 << 5 = 32)
  public const BOUNDARY_BIT_FOREIGN_EXEC: u8   = 7; // `ForeignCodeExecution : Unsafe` (mask 1 << 6 = 64)

  public const REACH_BIT_UNSAFE: u64         = 2;
  public const REACH_BIT_RAW_MEM_READ: u64   = 4;
  public const REACH_BIT_RAW_MEM_WRITE: u64  = 8;
  public const REACH_BIT_BORROW_UPGRADE: u64 = 16;
  public const REACH_MASK_UNSAFE_CHILDREN: u64 = 124; // bits 3..=7 (excludes parent bit 2)
  ```
  Each child atom's `boundary_parent_mask` includes `REACH_BIT_UNSAFE | self_bit`.
- **`ProviderTable` admission extensions (`build/providers.omg`):**
  ```omega
  // Add to ProviderTable (all ZII = 0 => deny-all by default):
  admitted_unsafe_mask: u64;    // Exact child atoms admitted via Build::enable_unsafe::<Atom>
  edge_unsafe_mask: [u64; 64];  // Per-dependency-edge unsafe reach ceiling (0 = deny all)
  wcsu_limit_bytes: u64;        // Provisioned root stack ceiling in bytes (0 = report-only)
  ```
- **Flat SoA `AccessPolicyTable` in `ProgramArena`** (indexed by `domain_bit 1..=63`, slot `0` = ZII sentinel):
  ```omega
  public const ISSUANCE_ONLY: u8         = 0; // ZII default: fail closed (empty routes => nobody)
  public const ISSUANCE_UNRESTRICTED: u8 = 1;

  public const OBS_STABLE: u8       = 0;
  public const OBS_INACCESSIBLE: u8 = 1;
  public const OBS_EXTERNAL: u8     = 2;
  public const OBS_ATOMIC: u8       = 3;

  public data AccessPolicyTable {
      has_policy: [u8; 64];         // 1 if domain declares `access Policy;`
      issuance_kind: [u8; 64];      // ISSUANCE_* (0 = Only, 1 = Unrestricted)
      issuance_first: [u16; 64];    // Slice into route_decls[]
      issuance_count: [u8; 64];
      reader_restricted: [u8; 64];  // 0 = unrestricted axis; 1 = allowlist (count 0 => deny-all)
      reader_first: [u16; 64];
      reader_count: [u8; 64];
      writer_restricted: [u8; 64];  // 0 = unrestricted axis; 1 = allowlist (count 0 => deny-all)
      writer_first: [u16; 64];
      writer_count: [u8; 64];
      obs_kind: [u8; 64];           // OBS_*
      route_decls: [u16; 256];      // Authorized DeclIds (exact machine or trait req)
      route_count: u16;             // <= 255
  }
  ```
- **Flat SoA `WorkTable` in `ProgramArena`** (indexed by `DeclId 1..=511`, slot `0` = ZII sentinel):
  ```omega
  public const WORK_UNKNOWN: u8   = 0;
  public const WORK_BOUNDED: u8   = 1;
  public const WORK_NO_FINITE: u8 = 2;

  public data WorkTable {
      work_status: [u8; 512];       // WORK_*
      work_bound: [u64; 512];       // Proved Schedule-1 max logical work units
      work_req_ceiling: [u64; 512]; // Optional requested certificate ceiling (0 = none)
      wcsu_bytes: [u64; 512];       // Derived worst-case stack demand in bytes
  }
  ```

### 2.2 `arena/flat_ir.omg` Additions (Continuing After M11's `OP_SQUASH_ELIM = 65`)
```omega
public const OP_ATOMIC_LOAD: u8       = 66; // dst=ValId, arg0=ptr ValId/PlaceId, imm=ORD_*
public const OP_ATOMIC_STORE: u8      = 67; // arg0=ptr, arg1=val ValId, imm=ORD_*
public const OP_ATOMIC_SWAP: u8       = 68; // dst=ValId(displaced), arg0=ptr, arg1=new ValId, imm=ORD_*
public const OP_ATOMIC_CAS: u8        = 69; // dst=ValId(outcome), arg0=ptr, arg1=call_args[exp,des], imm=(cas_kind<<8)|(fail_ord<<4)|succ_ord
public const OP_ATOMIC_RMW: u8        = 70; // dst=ValId(prior), arg0=ptr, arg1=rhs ValId, imm=(rmw_op<<4)|ORD_*
public const OP_ATOMIC_FENCE: u8      = 71; // imm=ORD_RECEIVE(1)|ORD_PUBLISH(2)|ORD_RECEIVE_PUBLISH(3)
public const OP_NATIVE_BORROW_AT: u8  = 72; // dst=ValId(@T/@mutable T), arg0=addr ValId(TY_ADDRESS), imm=ACCESS_SHARED(1)|ACCESS_MUT(2)
public const OP_NATIVE_UPGRADE_MUT: u8 = 73; // dst=ValId(@mutable T), arg0=shared_borrow PlaceId
public const OP_EXTENT_SPLIT: u8      = 74; // dst=ValId(pair), arg0=parent Extent PlaceId, arg1=split_len ValId
public const OP_EXTENT_MERGE: u8      = 75; // dst=ValId(Extent), arg0=left Extent PlaceId, arg1=right Extent PlaceId

// Atomic ordering codes (proof-static imm values):
public const ORD_NO_ORDERING: u64     = 0;
public const ORD_RECEIVE: u64         = 1;
public const ORD_PUBLISH: u64         = 2;
public const ORD_RECEIVE_PUBLISH: u64 = 3;
public const ORD_GLOBAL_ORDER: u64    = 4;

// CAS kind (imm >> 8) & RMW op (imm >> 4):
public const CAS_OBSERVE_DECISIVE: u64 = 0; // AtomicCompareExchange<T>
public const CAS_OBSERVE_ONCE: u64     = 1; // AtomicCompareExchangeOnce<T>
public const CAS_TRY_DECISIVE: u64     = 2; // AtomicTryExchange<T, Key>
public const CAS_TRY_ONCE: u64         = 3; // AtomicTryExchangeOnce<T, Key>

public const RMW_ADD: u64 = 0;
public const RMW_SUB: u64 = 1;
public const RMW_AND: u64 = 2;
public const RMW_OR: u64  = 3;
public const RMW_XOR: u64 = 4;
```

### 2.3 New Diagnostic Codes (`pass3_check/check.omg`, Continuing After M11's `CHK_QUANTIFIER_FAIL = 62`)
```omega
public const CHK_ATOMIC_INVALID_ORD: u8   = 63; // Illegal ordering for load/store/CAS/fence, or fail_ord > succ_ord
public const CHK_ATOMIC_MULTIPLICITY: u8  = 64; // Non-[copy] on load/observing-CAS, [linear] on store, or unsupported width/align
public const CHK_ACCESS_POLICY_DENIED: u8 = 65; // Unauthorized domain issuance route, or caller not in reader/writer allowlist
public const CHK_UNSAFE_NOT_ADMITTED: u8  = 66; // Missing Build::enable_unsafe::<Atom>, edge ceiling, or illegal enable_unsafe::<Unsafe>
public const CHK_EXTENT_CONSERVATION: u8  = 67; // Split/merge violates parent=separate(children), no-wrap bound, or missing Granted
public const CHK_WCSU_EXCEEDED: u8        = 68; // Derived worst-case stack demand exceeds provisioned wcsu_limit_bytes
public const CHK_WORK_BOUND_EXCEEDED: u8  = 69; // Schedule-1 work exceeds ceiling, or Unknown/NoFiniteGuarantee on bounded request
```

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- **Zero new reserved keywords:** `access`, `address`, `NoOrdering`, `Receive`, `Publish`, `ReceivePublish`, `GlobalOrder`, and `Unsafe` remain contextual `TOK_IDENT`s matched via `span_eq` or core module imports (`{omega}/language/core/unsafe.omg`, `{omega}/language/core/access/access.omg`, `{omega}/language/core/atomic.omg`).

### 3.2 `pass1_index/index.omg`
1. **Pre-seed core identities:** Seed `TY_ADDRESS = 22` (`size = 8, align = 8, COPY_COPY`) and `Unsafe` + its 5 child boundary bits (`2..=7`) in `EffectTable` with parent-mask closure (`boundary_parent_mask[child] = REACH_BIT_UNSAFE | (1 << (bit - 1))`).
2. **Core module recognizers:** Record import aliases for `{omega}/language/core/unsafe.omg` (`prog.unsafe_import_id`), `{omega}/language/core/access/access.omg` (`prog.access_import_id`), and `{omega}/language/core/atomic.omg` (`prog.atomic_import_id`).
3. **Domain `access` clause (`scan_domain`):** Parse optional `access PolicyName[<args>];` on `domain Carrier::Name [requires ...] [access Policy] [dropped by fn];`. Populate `prog.access_policies[dom_bit]`:
   - `IssuedBy<|reflect|::callable(r)>` / `IssuedByAny<N, [...]>` -> `issuance_kind = ISSUANCE_ONLY`, resolve exact `DeclId`s into `route_decls[]` (reject ambiguous overloads or conformers named directly instead of their requirement).
   - Named `AccessPolicy` -> extract `Issuance`, `allow_readers`, `allow_writers`, and `obs_kind` into `AccessPolicyTable`. If `Issuance` is omitted/zeroed, default to `ISSUANCE_ONLY` with `count = 0` (fail closed).
   - Intersect parent domain's `AccessPolicyTable` restrictions onto child domains in a 2-state post-scan pass (depth <= 8).
4. **Build admission validation:** When populating `ProviderTable` from Build policy calls (`Build::enable_unsafe::<Atom>`), reject `Atom == Unsafe` (bit 2) immediately with `CHK_UNSAFE_NOT_ADMITTED`; only set bits in `REACH_MASK_UNSAFE_CHILDREN`.

### 3.3 `pass2_lower/lower.omg`
1. **Atomics:** Recognize core atomic ops (`AtomicLoad::load`, `AtomicStore::store`, `AtomicSwap::swap`, `AtomicCompareExchange[Once]::compare_exchange`, `AtomicTryExchange[Once]::try_exchange`, `AtomicFetch{Add,Sub,And,Or,Xor}::fetch_*`, `Atomic::fence`). Evaluate ordering argument(s) as proof-static `ORD_*` constants (reject non-static runtime ordering values with `CHK_ATOMIC_INVALID_ORD`) and emit `OP_ATOMIC_*`. For `OP_ATOMIC_CAS`, push `[expected_val, desired_val]` into `ir.call_args[]`.
2. **`native_borrows`:** Recognize `|<unsafe>|::borrow_at::<T>(addr)` -> `OP_NATIVE_BORROW_AT(imm = ACCESS_SHARED)`, `|<unsafe>|::borrow_mutable_at::<T>(addr)` -> `OP_NATIVE_BORROW_AT(imm = ACCESS_MUT)`, and `|<unsafe>|::upgrade_mutability::<T>(r)` -> `OP_NATIVE_UPGRADE_MUT`.
3. **Storage authority (`Extent`):** Lower `split_vacant_extent` / `merge_vacant_extents` to `OP_EXTENT_SPLIT` / `OP_EXTENT_MERGE`, treating input `Extent` places as linear moves (`OP_MOVE` semantics) so M5 clears `place_init_mask` / `place_linear_mask` on the consumed inputs.
4. **Logical work:** Emit **no** runtime work-counter instructions; Schedule-1 accounting reads `FlatIR` directly in Pass 3.

### 3.4 `pass3_check/check.omg`
1. **Domain `access` enforcement:**
   - At `OP_ADMIT_DOMAIN(added_mask)`: for each bit `b` set in `added_mask`, if `has_policy[b] == 1 && issuance_kind[b] == ISSUANCE_ONLY`, verify `ir.decl_id` (or its exact `sat_trait_decl`) appears in `route_decls[issuance_first[b]..]` -> else `CHK_ACCESS_POLICY_DENIED`.
   - At `OP_READ`/`OP_FIELD_READ`/`OP_DEREF_READ`/`OP_ATOMIC_LOAD`: for every domain bit `b` on the subject's `domain_mask` with `reader_restricted[b] == 1`, verify `ir.decl_id` is in `route_decls[reader_first[b]..]` -> else `CHK_ACCESS_POLICY_DENIED`.
   - At `OP_STORE`/`OP_FIELD_WRITE`/`OP_DEREF_WRITE`/`OP_ATOMIC_STORE`: check `writer_restricted[b]` -> else `CHK_ACCESS_POLICY_DENIED`. At `OP_ATOMIC_SWAP`/`OP_ATOMIC_CAS`/`OP_ATOMIC_RMW`: check **both** reader and writer allowlists.
2. **Atomic validation (`check_atomic_inst`):**
   - **Width/alignment:** Target element type `T` must have `byte_size ∈ {1, 2, 4, 8}` and `align == byte_size` -> else `CHK_ATOMIC_MULTIPLICITY`.
   - **Ordering legality:**
     - `OP_ATOMIC_LOAD`: require `ord ∈ {ORD_NO_ORDERING, ORD_RECEIVE, ORD_GLOBAL_ORDER}` -> else `CHK_ATOMIC_INVALID_ORD`.
     - `OP_ATOMIC_STORE`: require `ord ∈ {ORD_NO_ORDERING, ORD_PUBLISH, ORD_GLOBAL_ORDER}` -> else `CHK_ATOMIC_INVALID_ORD`.
     - `OP_ATOMIC_CAS`: `succ = imm & 15`, `fail = (imm >> 4) & 15`. Require `succ <= 4`, `fail ∈ {0, 1, 4}`, and `(fail == 0) || (fail == 1 && (succ == 1 || succ == 3 || succ == 4)) || (fail == 4 && succ == 4)` -> else `CHK_ATOMIC_INVALID_ORD`.
     - `OP_ATOMIC_FENCE`: require `ord ∈ {ORD_RECEIVE, ORD_PUBLISH, ORD_RECEIVE_PUBLISH}` -> else `CHK_ATOMIC_INVALID_ORD`.
   - **Multiplicity:**
     - `OP_ATOMIC_LOAD` and `OP_ATOMIC_CAS` with `cas_kind ∈ {0, 1}`: require `T.copy_kind == COPY_COPY` -> else `CHK_ATOMIC_MULTIPLICITY`.
     - `OP_ATOMIC_STORE`: require `T.copy_kind != COPY_LINEAR` -> else `CHK_ATOMIC_MULTIPLICITY`.
     - `OP_ATOMIC_SWAP` and `OP_ATOMIC_CAS` with `cas_kind ∈ {2, 3}`: allow `COPY_AFFINE` / `COPY_LINEAR`, transferring linear obligation from `desired` to the slot and from the displaced result to `dst`.
3. **`native_borrows` validation (fail closed!):**
   - `OP_NATIVE_BORROW_AT`:
     - Require `ir.vals[arg0].type_id == TY_ADDRESS`.
     - Compute `req_atom = (imm == ACCESS_SHARED) ? REACH_BIT_RAW_MEM_READ : (REACH_BIT_RAW_MEM_READ | REACH_BIT_RAW_MEM_WRITE)`.
     - Check M8 caller reach ceiling (`(req_atom | REACH_BIT_UNSAFE) ⊆ ceil_reaches`, else `CHK_EFFECT_REACHES`) and record in `derived_reaches`.
     - Check Build admission: `(req_atom & ~prov.admitted_unsafe_mask) == 0` AND dependency edge ceiling -> else `CHK_UNSAFE_NOT_ADMITTED`.
     - Allocate loan `lid` with `loan_kind = imm`, `loan_root = 0`, `loan_origin_param = 255` (caller-chosen lifetime), `val_loan_id[dst] = lid`.
   - `OP_NATIVE_UPGRADE_MUT`:
     - Look up `plid = cs.place_loan_id[arg0]`; require `plid > 0 && loan_active[plid] == LOAN_ACTIVE && loan_kind[plid] == ACCESS_SHARED` (else `CHK_BORROW_CONFLICT`).
     - Check M8 reach (`REACH_BIT_BORROW_UPGRADE | REACH_BIT_UNSAFE`) and Build admission `(REACH_BIT_BORROW_UPGRADE & ~prov.admitted_unsafe_mask) == 0` -> else `CHK_UNSAFE_NOT_ADMITTED`.
     - Suspend parent (`loan_active[plid] = LOAN_SUSPENDED`, `loan_child_cnt[plid] += 1`), allocate child `clid` with `loan_kind = ACCESS_MUT`, `loan_parent = plid`, `loan_root = loan_root[plid]`, `loan_field_mask = loan_field_mask[plid]`, `loan_origin_param = loan_origin_param[plid]`, preserving `domain_mask`.
4. **Storage authority & `Extent` conservation (`OP_EXTENT_SPLIT` / `OP_EXTENT_MERGE`):**
   - Require `Extent::Granted` bit set on input `domain_mask`, consume input linear bit in `place_linear_mask`.
   - `OP_EXTENT_SPLIT`: prove `0 <= split_len <= parent.length` (via M3/M11 interval & relational facts) and `embed(base) + embed(length) <= address::Bound` -> else `CHK_EXTENT_CONSERVATION`. Establish `left.len == split_len`, `right.base == base + split_len`, `right.len == length - split_len`.
   - `OP_EXTENT_MERGE`: prove `embed(left.base) + embed(left.length) == embed(right.base)` and `embed(left.base) + embed(left.length) + embed(right.length) <= address::Bound` -> else `CHK_EXTENT_CONSERVATION`.
5. **Logical work (Schedule 1) & WCSU post-pass (2-state topological DAG walk):**
   - For each reachable block `b = 1..=ir.block_count`:
     - `blk_work = count(inst in b where (inst.flags & INST_ERASED) == 0) + 1` (terminator edge), plus `sum(prog.work.work_bound[callee])` for each `OP_CALL` in `b`.
     - `max_work[b] = max(max_work[pred]) + blk_work`.
   - If `TermTable.in_cycle[d] == 1` (without a proved quantitative iteration bound) or any callee has `WORK_UNKNOWN` / `WORK_NO_FINITE`, set `work_status[d]` accordingly; otherwise set `WORK_BOUNDED` and `work_bound[d] = max_over_return_blocks(max_work[b])`.
   - If `work_req_ceiling[d] > 0` and (`work_status[d] != WORK_BOUNDED || work_bound[d] > work_req_ceiling[d]`) -> `CHK_WORK_BOUND_EXCEEDED`.
   - **WCSU:** `wcsu_bytes[d] = align16(ir.frame_bytes + 48) + max_over_non_tail_calls(prog.work.wcsu_bytes[callee])` (`OP_TAIL_CALL` contributes `0`). If `prov.wcsu_limit_bytes > 0 && wcsu_bytes[d] > prov.wcsu_limit_bytes` -> `CHK_WCSU_EXCEEDED`.

### 3.5 `pass4_emit/emit.omg` (x86-64 TSO Codegen)
- **`OP_ATOMIC_LOAD` (1/2/4/8-byte aligned):** On x86-64 TSO, aligned `mov` provides `NoOrdering`, `Receive`, and `GlobalOrder` load semantics (paired with `xchg` for `GlobalOrder` stores). Load ptr into `rcx`, emit width-sized `mov rax, [rcx]` (`48 8B 01` for 64-bit, `8B 01` for 32-bit, `0F B7 01` for 16-bit, `0F B6 01` for 8-bit).
- **`OP_ATOMIC_STORE`:**
  - `ORD_NO_ORDERING` / `ORD_PUBLISH`: aligned `mov [rcx], rax` (`48 89 01` / `89 01` / `66 89 01` / `88 01`).
  - `ORD_GLOBAL_ORDER`: `xchg [rcx], rax` (`48 87 01` / `87 01` / `66 87 01` / `86 01` — implicit `LOCK`, full sequential consistency barrier without `mfence`).
- **`OP_ATOMIC_SWAP`:** `xchg [rcx], rax` (displaced prior value returned in `rax`).
- **`OP_ATOMIC_CAS`:** Load `ptr -> rcx`, `expected -> rax`, `desired -> rdx`; emit `lock cmpxchg [rcx], rdx` (`F0 48 0F B1 11` for 64-bit, `F0 0F B1 11` for 32-bit, `F0 66 0F B1 11` for 16-bit, `F0 0F B0 11` for 8-bit). Use `sete r8b` to materialize canonical tag `1` (`Exchanged`) vs `0` (`Mismatched`) and store payload (`rax` for observed/displaced, `rdx` for rejected `TryExchange` proposal).
- **`OP_ATOMIC_RMW`:**
  - `RMW_ADD`: `lock xadd [rcx], rax` (`F0 48 0F C1 01` for 64-bit; prior value in `rax`).
  - `RMW_SUB`: `neg rax` (`48 F7 D8`), then `lock xadd [rcx], rax`.
  - `RMW_AND` / `RMW_OR` / `RMW_XOR`: bounded CAS loop (`mov rax, [rcx]; .L: mov r8, rax; <and|or|xor> r8, rdx; lock cmpxchg [rcx], r8; jne .L`; prior value in `rax`).
- **`OP_ATOMIC_FENCE`:** Compiler-only barrier on x86-64 TSO (`0` emitted bytes for `Receive`/`Publish`/`ReceivePublish`; prevents cross-fence instruction reordering).
- **`OP_NATIVE_BORROW_AT` / `OP_NATIVE_UPGRADE_MUT`:** Zero-cost 8-byte pointer copy (`mov rax, [rbp - off]` -> dst slot; for slice upgrade, copy ptr + len).
- **`OP_EXTENT_SPLIT` / `OP_EXTENT_MERGE`:** Pure register arithmetic on `(base, len)` fields; zero runtime tags or allocator calls.
- **`logical_work`:** Emits **0 bytes** in native code.

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi*) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | Storage authority: routed `Extent::Granted` & linearity | Obtain `e: Extent in Extent::Granted` from authorized `ExtentRootProvider::grant`, transfer/consume before return | Fabricate `Extent { base: a, length: 64 } as +Extent::Granted` outside authorized route -> `CHK_ACCESS_POLICY_DENIED`; drop `e` -> `CHK_LINEAR_UNCONSUMED` |
| **T2** | Storage authority: `Extent` split/merge conservation | Split `e` (len `128`) at `64` into disjoint `l`, `r`; merge `(l, r)` back into `128`-byte `Extent in Granted` | Split at `k = 200 > 128`, or merge non-adjacent extents (`l.base + l.len != r.base`) -> `CHK_EXTENT_CONSERVATION` |
| **T3** | Domain `access` reader/writer allowlists | `domain Acc::Guarded access AccPolicy` allowing `deposit` in `allow_writers`; `deposit` updates `a.balance` | Unlisted machine `rogue_set` writing `a.balance` -> `CHK_ACCESS_POLICY_DENIED` |
| **T4** | Atomic load/store + ordering legality | `AtomicLoad` (`Receive`/`GlobalOrder`) + `AtomicStore` (`Publish`/`GlobalOrder`) on `u64` (native `mov`/`xchg`) | `AtomicLoad` with `Publish` or `AtomicStore` with `Receive` -> `CHK_ATOMIC_INVALID_ORD` |
| **T5** | Atomic CAS + failure ordering & multiplicity | `AtomicCompareExchange<u64>` with `(ReceivePublish, Receive)` returning `Exchanged` / `Mismatched(obs)` (`lock cmpxchg`) | (a) CAS with `fail = Publish` or `fail = GlobalOrder > succ = Receive` -> `CHK_ATOMIC_INVALID_ORD`; (b) `AtomicCompareExchange` on `[linear]` -> `CHK_ATOMIC_MULTIPLICITY` |
| **T6** | Atomic RMW `FetchAdd` / `Swap` + linear custody | `AtomicFetchAdd<u64>` (`GlobalOrder`, `lock xadd`) returning prior; `AtomicSwap` conserving `[linear]` carrier | `AtomicStore` overwriting a `[linear]` carrier -> `CHK_ATOMIC_MULTIPLICITY` |
| **T7** | `native_borrows`: `borrow_mutable_at` Build admission | `\|unsafe\|::borrow_mutable_at::<u8>(addr)` with `Build::enable_unsafe::<RawMemoryRead>` + `<RawMemoryWrite>` (native test; Psi rejects address-to-borrow per spec) | (a) Missing `RawMemoryWrite` opt-in -> `CHK_UNSAFE_NOT_ADMITTED`; (b) `Build::enable_unsafe::<Unsafe>(build)` -> `CHK_UNSAFE_NOT_ADMITTED` |
| **T8** | `native_borrows`: `upgrade_mutability` reborrow & conflict | `\|unsafe\|::upgrade_mutability::<u64>(r)` admitted with `BorrowMutabilityUpgrade`, writes `$m = 7`, ends `m`, then reads `$r` | (a) Missing `BorrowMutabilityUpgrade` (or dependency edge ceiling) -> `CHK_UNSAFE_NOT_ADMITTED`; (b) reading `$r` while `m` is active -> `CHK_BORROW_CONFLICT` |
| **T9** | `logical_work` (Schedule 1) & WCSU bounds | Acyclic branching machine proved `WORK_BOUNDED` `<= K` and `wcsu_bytes <= limit` (0 work-meter bytes emitted) | Machine exceeding ceiling `K` or unmeasured cycle requesting finite bound -> `CHK_WORK_BOUND_EXCEEDED`; frame > `wcsu_limit_bytes` -> `CHK_WCSU_EXCEEDED` |

*\*Note on T7: per `wiki/spec/resources/native_borrows.md#forming-a-borrow`, the Psi interpreter rejects execution paths invoking `borrow_at`/`borrow_mutable_at`, so T7's positive twin is verified via native execution while Psi confirms the spec-mandated interpreter refusal.*

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA tables:** `AccessPolicyTable` (`[u8; 64]`, `[u16; 64]`, `route_decls: [u16; 256]`), `WorkTable` (`[u8; 512]`, `[u64; 512]`), and `ProviderTable.edge_unsafe_mask[64]` are flat 1D arrays with sentinel `0` and zero nested structs/arrays.
2. **$O(1)$ admission & ordering checks:** `native_borrows` admission is a single bitwise test `(req_atom & ~prov.admitted_unsafe_mask) == 0`; atomic ordering legality is a small acyclic helper over `u64` constants (`0..=4`) with zero loops.
3. **Strict 2-state loops + explicit bounds:** Route allowlist scans (`route_idx < 256`), parent-policy intersection (`dom_bit < 64`, `depth < 8`), and the Schedule-1 / WCSU topological DAG pass (`blk < 32`, `inst < 512`) are all 2-state tail-recursive loops (`walk` <-> `step`) calling standalone acyclic helpers so `source-rust` discharges array bounds in $O(1)$.
4. **Pass by reference & zero native bloat:** Pass `@AccessPolicyTable`, `@ProviderTable`, `@mutable WorkTable` by reference; `logical_work` and `AccessPolicyTable` add **0** bytes to `CfgStates` and **0** bytes to emitted native binaries.
