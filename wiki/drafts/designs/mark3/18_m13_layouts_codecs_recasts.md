# MARK III Milestone 13 Blueprint: Layouts, Wire `codecs`, `recasts`, and `byte_views`

**Builds on:** M2 (`07_tier1_blueprints.md` — `TypeEntry`, `resolve_layouts`, `align_up`), M5 (`10_m5_ownership_loans_lifetimes.md` — per-field NLL loans, reborrow lineage, `[linear]`/`[copy]`), M9 (`14_m9_domains_and_cleanup.md` — `domain_mask`, invariant windows), M12 (`17_m12_resources_and_authority.md` — `AccessPolicyTable`, `OBS_*`, `OP_EXTENT_MERGE = 75`, `CHK_WORK_BOUND_EXCEEDED = 69`).  
**Governing Spec:** `wiki/spec/layouts/plans.md`, `wiki/spec/layouts/codecs.md`, `wiki/spec/layouts/recasts.md`, `wiki/spec/terminal-psi/byte_views.md`.

---

## 1. Spec Rules Summary

### 1.1 Layout Plans (`wiki/spec/layouts/plans.md`)
- **Library-authored representation families (`#policy-evaluation-and-schema`, `#representation-applications`):** `data` declarations define semantic structure only, never an ambient storage layout. There is no `[packed]` attribute, `#[repr(...)]`, or `data T in Policy`. Explicit fixed storage uses `LayoutStorage<T, Policy>` where `Policy` is an explicitly named implementation of `FixedLayout<T>` (`machine plan(schema: Schema, target: LayoutTarget) -> LayoutPlan reaches none terminates;`). Library families expose transparent generic aliases (e.g., `public data CLayout<T> = LayoutStorage<T, CAbiPolicy<T>>;`, `public data PackedLayout<T> = LayoutStorage<T, PackedPolicy<T>>;`).
- **Home-layout realization (`#home-layout-realization`):** Default storage may pack fields or eliminate tags/storage while preserving all semantics, layout queries, recasts, and ABI commitments.
- **Closed placement vocabulary (`#placement-vocabulary`):** `FieldPlan` variants are `At(offset)`, `IntegerAt(offset, stored_width, Signed|Unsigned)`, `Bits(container, container_width, destination_lsb, source_lsb, width)`, `Varint(tag)`, and `LengthPrefixed(tag)`. Entries use compiler-issued schema field keys; `Bits` fragments must tile the field's exact representation width.
- **Validation & demand-driven formation (`#validation-and-identity`, `#layout-demand-and-validation`):** Validate field coverage, bounded sizes/offsets/alignments, non-overlapping non-overlay destinations, exact bit-fragment tiling, and acyclicity on demand. Optional stable `#N` field/case identities and `retired #N;` are all-or-nothing per scope.
- **Queries (`#size-and-alignment-queries`):** `size_of::<T>()` and `align_of::<T>()` return `u64` for the selected target and validated layout (including padding; erased fields contribute 0 bytes; reject dynamic or proof-only types). `align_of(value)` observes live storage location alignment.

### 1.2 Wire `codecs` (`wiki/spec/layouts/codecs.md`)
- **Ordinary checked library requirements (`#representation-conversions`, `#unknown-members-and-remainder-custody`):** Encoding/decoding are explicit library implementations of `Encode<Policy, Value>`, `StrictDecode<Policy, Value>`, `ProjectingDecode<Policy, Value>`, `PreservingDecode<Policy, Value>`, and `TryFrom<Source, Destination, Error>` / `Representation<...>` (from `{omega}/language/core/wire.omg` and `representation.omg`).
- **Fail-closed decoding & fixed endianness (`#boundary-establishment`, `#compact-binary-policy`):** Raw bytes are never an established `T`. Fixed-endian (`le`/`be`) wire loads/stores require exact buffer bounds (`offset + width <= len`). Fallible decoders return `DecodeResult<T>` (`Invalid = 0`, `Sound(value) = 1`); infallible `From` is permitted only when totality is proved. `compact_binary` uses canonical minimal LEB128 (+ zigzag for signed), `0`/`1` for `bool`, and length-delimited nested records, rejecting truncation, noncanonical encodings, and out-of-range values.

### 1.3 `recasts` (`wiki/spec/layouts/recasts.md`)
- **Zero-copy borrowed reinterpretation (`#shared-and-mutable-views`):** `@x as @Target` and `@mutable x as @mutable Target` borrow the identical backing storage under a new shape, preserving address, access authority, provenance, domain `access` policies, and lifetime. Value-level `bits as f32` is not an owned aggregate bit-cast.
- **Fail-closed soundness conditions:**
  1. **Geometry:** Same `byte_size` (or exact element tiling `src_stride % dst_stride == 0` with `dst_stride > 0` for unsized views) and `dst.align <= src.align` (or proved `align_of(src) >= dst.align`).
  2. **No padding exposure:** Source must have no uninitialized padding bytes (`TYF_NO_PADDING`) whenever target reads bytes outside identical source leaf offsets.
  3. **Bit-pattern validity:** Let `S` and `T` be valid bit sets. Shared recast requires `S => T` (target has `TYF_ALL_BITS_VALID` or identical/wider leaf validity; rejects `bool`, sums/tags, borrows, bounded/domain types as raw targets). Immediate mutable recast requires `S <=> T` (both `TYF_ALL_BITS_VALID`, no stripped domain/invariant predicates) so writes leave source valid on loan end.
  4. **Access authority (`#access-authority-and-concurrent-observation`):** Cannot widen `@` to `@mutable`, cannot bypass `OBS_ATOMIC`/`OBS_EXTERNAL` protocols, cannot strip `AccessPolicyTable` restrictions, and cannot violate `[linear]`/`[copy]` custody.
- **Slices & fixed-array references (`#fixed-extent-view-of-a-slice`):** `@[T; N] as @[T]` is always valid (extent `N`); `@[T] as @[T; N]` requires proved `len == N`.
- **Deferred establishment (`#deferred-establishment-on-exclusive-storage-casts`):** An exclusive recast may open an invariant window when target validity is not yet proved; whole-`T` reads/escapes are forbidden until all fields are initialized, and source handback obligations remain enforced at loan end.

### 1.4 `byte_views` (`wiki/spec/terminal-psi/byte_views.md`)
- **Distinct view families (`#values-and-observations`, `#element-typed-slice-views`):** `@[u8]` (unrestricted) / `@mutable [u8]` (affine, exclusive) are raw-octet views; `@[T]` / `@mutable [T]` are element-typed slice views. Byte and element counts are never conflated.
- **Bounds custody:** `ByteSequenceLength` / `ElementViewLength` observe the exact descriptor; `Read`/`Write` require a dominating length observation of the *identical* view and `index < length`; `Subslice` requires `start <= end && end <= length`.
- **View establishment (`#collection-view-establishment`):**
  - Typed storage -> `@[u8]` requires `TYF_NO_PADDING` (no uninitialized padding exposure).
  - Typed storage -> `@mutable [u8]` requires `TYF_NO_PADDING | TYF_ALL_BITS_VALID` and no overlapping domain predicates.
  - `WholeRepresentation` (`@[S]` -> `@[T]`): both `TYF_NO_PADDING | TYF_ALL_BITS_VALID`, `T.byte_size > 0`, `S.byte_size % T.byte_size == 0`, `T.align <= S.align`, and scaled count fits `u64`.
  - `RepresentationBytes { start, end }`: `start <= end <= source_extent`, `(end - start) % elem_stride == 0`, `elem_stride > 0`, and `T` has `TYF_NO_PADDING | TYF_ALL_BITS_VALID`.

---

## 2. Data Structures (SoA, Fixed-Capacity, M4–M12-Aligned)

### 2.1 `arena/program.omg` Additions
- **Extend `TypeEntry` kind & flags** (uses the 2 free bits `64` and `128` in `TypeEntry.flags: u8` — zero size increase to `TypeEntry`!):
  ```omega
  public const TYK_LAYOUT_STORAGE: u8 = 7; // LayoutStorage<T, Policy>: elem_ty=T, decl_id=plan_id

  // Continuing after TYF_NEVER = 32:
  public const TYF_NO_PADDING: u8     = 64;  // Every byte in [0, byte_size) is initialized semantic storage
  public const TYF_ALL_BITS_VALID: u8 = 128; // Every bit pattern in [0, byte_size) is a valid T inhabitant
  ```
- **Extend `Member` and `Decl`:**
  - `Member`: add `stable_id: u64; has_stable_id: u8;` (for `#N` numbered schemas; ZII = 0 = unnumbered).
  - `Decl`: add `layout_plan_id: u16; explicit_align: u64;` (0 = home layout / natural alignment).
- **Flat SoA `LayoutPlanTable` in `ProgramArena`** (ZII sentinel slot `0`; live plans `1..=plan_count`):
  ```omega
  public const BYTE_ORDER_NATIVE: u8 = 0;
  public const BYTE_ORDER_LE: u8     = 1;
  public const BYTE_ORDER_BE: u8     = 2;

  public const LPF_VALIDATED: u8      = 1;
  public const LPF_DYNAMIC: u8        = 2;
  public const LPF_NO_PADDING: u8     = 4;
  public const LPF_ALL_BITS_VALID: u8 = 8;
  public const LPF_PACKED: u8         = 16;

  public const FPLAN_NONE: u8         = 0;
  public const FPLAN_AT: u8           = 1; // At(offset)
  public const FPLAN_INT_AT: u8       = 2; // IntegerAt(offset, stored_width, Signed=1/Unsigned=0)
  public const FPLAN_BITS: u8         = 3; // Bits(container, container_width, dst_lsb, src_lsb, width)
  public const FPLAN_VARINT: u8       = 4; // Varint(tag)
  public const FPLAN_LEN_PREFIXED: u8 = 5; // LengthPrefixed(tag)

  public data LayoutPlanTable {
      plan_count: u16;              // <= 63
      plan_target_decl: [u16; 64];  // Semantic data DeclId
      plan_policy_decl: [u16; 64];  // Named FixedLayout<T> impl DeclId
      plan_byte_order: [u8; 64];    // BYTE_ORDER_*
      plan_flags: [u8; 64];         // LPF_* bitmask
      plan_size_fixed: [u64; 64];   // Validated fixed byte size
      plan_align: [u64; 64];        // Validated byte alignment (power of 2, >= 1)
      plan_first_entry: [u16; 64];  // Contiguous slice start in entry_*[]
      plan_entry_count: [u8; 64];

      entry_count: u16;             // <= 255
      entry_field_key: [u16; 256];  // 0-based schema field index
      entry_kind: [u8; 256];        // FPLAN_*
      entry_offset: [u64; 256];     // Byte offset (At/IntegerAt) or container offset (Bits)
      entry_width: [u16; 256];      // stored_width (IntegerAt) or bit width (Bits)
      entry_aux: [u64; 256];        // Bits: (container_w<<32)|(dst_lsb<<16)|src_lsb; IntAt: signed; Wire: tag
  }
  ```

### 2.2 `arena/flat_ir.omg` Additions (Continuing After M12's `OP_EXTENT_MERGE = 75`)
```omega
public const OP_RECAST: u8        = 76; // dst=ValId(@Target/@mut Target), arg0=src Place/Val, type_id=dst Ty, imm=(flags<<8)|access
public const OP_BYTE_VIEW_EST: u8 = 77; // dst=ValId(hdr ptr), arg0=src PlaceId, arg1=hdr PlaceId, type_id=elem Ty, imm=(est_kind<<4)|access
public const OP_WIRE_LOAD: u8     = 78; // dst=ValId(scalar), arg0=byte_slice PlaceId, arg1=offset ValId, type_id=scalar Ty, imm=(byte_order<<8)|width
public const OP_WIRE_STORE: u8    = 79; // dst=byte_slice PlaceId, arg0=offset ValId, arg1=scalar ValId, type_id=scalar Ty, imm=(byte_order<<8)|width
public const OP_BITS_EXTRACT: u8  = 80; // dst=ValId, arg0=container ValId, arg1=src_lsb, imm=(dst_lsb<<16)|width
public const OP_BITS_INSERT: u8   = 81; // dst=container PlaceId, arg0=field ValId, arg1=src_lsb, imm=(dst_lsb<<16)|width
public const OP_ALIGN_OF_LOC: u8  = 82; // dst=ValId(TY_U64), arg0=PlaceId/borrow ValId

// OP_RECAST imm flags (imm >> 8):
public const RECAST_FLAG_DEFERRED: u64     = 1; // Exclusive deferred-establishment window
public const RECAST_FLAG_SLICE_TO_ARR: u64 = 2; // @[T] as @[T; N]
public const RECAST_FLAG_ARR_TO_SLICE: u64 = 4; // @[T; N] as @[T]

// OP_BYTE_VIEW_EST imm est_kind (imm >> 4):
public const BV_WHOLE_COLL: u64     = 0; // @[T; N] -> @[T] (or u8 -> byte view)
public const BV_WHOLE_REPR: u64     = 1; // @[S] -> @[T] exact tiling
public const BV_REPR_BYTES: u64     = 2; // fixed byte backing [start..end) -> @[T] (call_args=[start, end])
public const BV_TYPED_TO_BYTES: u64 = 3; // @T / @mutable T -> @[u8] / @mutable [u8]
```

### 2.3 New Diagnostic Codes (`pass3_check/check.omg`, Continuing After M12's `CHK_WORK_BOUND_EXCEEDED = 69`)
```omega
public const CHK_LAYOUT_PLAN_INVALID: u8  = 70; // Bad LayoutPlan: overlap, missing coverage, bad Bits tiling, cycle, or #N conflict
public const CHK_RECAST_GEOMETRY: u8      = 71; // Size mismatch, dst.align > src.align, non-tiling stride, or unproved slice len == N
public const CHK_RECAST_PADDING: u8       = 72; // Source lacks TYF_NO_PADDING (would expose uninitialized padding bytes)
public const CHK_RECAST_INVALID_BITS: u8  = 73; // Target/source lacks TYF_ALL_BITS_VALID (bool, sum, borrow, or domain/invariant conflict)
public const CHK_RECAST_AUTHORITY: u8     = 74; // Access widening, atomic/external bypass, stripped domain policy, or unfinished window
public const CHK_BYTE_VIEW_BOUNDS: u8     = 75; // Unproved offset + width <= len, start <= end <= len, or (end - start) % stride == 0
public const CHK_WIRE_DECODE_TOTALITY: u8 = 76; // Narrowing IntegerAt write or non-total wire decode without proved fit / DecodeResult
```

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- **Zero new reserved keywords:** `LayoutStorage`, `FixedLayout`, `CLayout`, `PackedLayout`, `size_of`, `align_of`, `retired`, and `FieldPlan` variants remain `TOK_IDENT` matched via `span_eq` / core imports (`{omega}/language/core/layout.omg`, `c_layout.omg`, `wire.omg`).
- Add `TOK_HASH` (`#`) if not already present so Pass 1 can parse stable `#N` field/case identities and `retired #N;`.

### 3.2 `pass1_index/index.omg`
1. **Stable `#N` identities:** In `scan_data`, parse optional `#N` on fields/cases and `retired #N;` items; enforce all-or-nothing numbering per scope and uniqueness/disjointness (`CHK_LAYOUT_PLAN_INVALID`).
2. **Representation applications:** Recognize `LayoutStorage<T, Policy>` and transparent aliases (`CLayout<T>`, `PackedLayout<T>`), interning `TYK_LAYOUT_STORAGE` with an entry in `prog.layout_plans`.
3. **Layout plan validation & `resolve_layouts` (2-state topological pass, depth <= 16):**
   - For explicit plans (`CAbiPolicy`, `PackedPolicy`, or evaluated `FixedLayout::plan`), validate every `FieldEntry`: valid schema key, non-overlapping byte/bit intervals within `size_fixed`, power-of-two `align >= 1`, complete coverage of non-erased fields, and exact bit tiling for `Bits` fragments (`CHK_LAYOUT_PLAN_INVALID`).
   - Compute `TYF_NO_PADDING` and `TYF_ALL_BITS_VALID` bottom-up on every `TypeEntry`:
     - **Primitives:** `u8..u64`, `i8..i64`, `f32`, `f64`, `TY_ADDRESS`, `TY_UNIT` -> `TYF_NO_PADDING | TYF_ALL_BITS_VALID`. `TY_BOOL`, `TYK_BORROW`, `TYK_SLICE` -> `TYF_NO_PADDING` only (`TYF_ALL_BITS_VALID = 0`). `TY_NEVER` -> `0`.
     - **Arrays `[T; N]`:** `byte_size = N * T.byte_size`, `align = T.align`; copy `TYF_NO_PADDING | TYF_ALL_BITS_VALID` from `T` (if `N == 0`, set both).
     - **Records (`TYK_RECORD` / `TYK_LAYOUT_STORAGE`):** `sum_leaf_bytes = sum(field.byte_size)` over non-erased fields. Set `TYF_NO_PADDING` iff `sum_leaf_bytes == record.byte_size` AND every field has `TYF_NO_PADDING` AND no `Bits` gaps. Set `TYF_ALL_BITS_VALID` iff `TYF_NO_PADDING` is set AND every field has `TYF_ALL_BITS_VALID` AND the `data` decl has `req_count == 0` (no data invariant restricting bit patterns).
     - **Sums (`TYK_SUM`):** Fail closed: `TYF_ALL_BITS_VALID = 0` (discriminant tag has invalid patterns); `TYF_NO_PADDING = 0` (tag/payload padding).

### 3.3 `pass2_lower/lower.omg`
1. **Layout queries:** Lower `size_of::<T>()` and `align_of::<T>()` to `OP_CONST_INT(TY_U64, prog.types[ty].byte_size / align)` (reject dynamic or unvalidated plans with `CHK_LAYOUT_PLAN_INVALID`). Lower `align_of(expr)` to `OP_ALIGN_OF_LOC`.
2. **Recasts:** Lower `@x as @Target` / `@mutable x as @mutable Target` to `OP_RECAST`, setting `RECAST_FLAG_ARR_TO_SLICE` (`@[T; N] -> @[T]`), `RECAST_FLAG_SLICE_TO_ARR` (`@[T] -> @[T; N]`), or `RECAST_FLAG_DEFERRED` (when exclusive recast targets a type requiring field-wise establishment).
3. **Byte views:** Lower `@arr as @[u8]`, `@mutable arr as @mutable [u8]`, `@rec as @[u8]`, and `EstablishElementView` / `RepresentationBytes` to `OP_BYTE_VIEW_EST` (allocating a 16-byte slice header `Place`; pushing `[start_val, end_val]` to `ir.call_args[]` for `BV_REPR_BYTES`).
4. **Wire codecs & bitfields:** Lower fixed-endian wire helpers (`read_{u,i}{16,32,64}_{le,be}`, `write_{u,i}{16,32,64}_{le,be}`) to `OP_WIRE_LOAD` / `OP_WIRE_STORE` with `BYTE_ORDER_LE` / `BYTE_ORDER_BE`. Lower `LayoutStorage` field accesses through `LayoutPlanTable.entry_offset` (`FPLAN_AT` / `FPLAN_INT_AT`) or `OP_BITS_EXTRACT` / `OP_BITS_INSERT` (`FPLAN_BITS`).

### 3.4 `pass3_check/check.omg`
1. **`check_recast_inst` (`OP_RECAST`):**
   - **Authority & access:** Reject if `dst_access == ACCESS_MUT && src_access != ACCESS_MUT` (`CHK_RECAST_AUTHORITY`). Reject if source carries `OBS_ATOMIC` or `OBS_EXTERNAL` without matching target protocol, or if target strips an active `AccessPolicyTable` restriction (`CHK_RECAST_AUTHORITY`). Preserve `[linear]` custody.
   - **Slice <-> array:** `RECAST_FLAG_ARR_TO_SLICE` sets `cs.slice_len_val[dst] = src_ty.array_len`. `RECAST_FLAG_SLICE_TO_ARR` requires dominating `slice_len_val` proved `lo == N && hi == N` (`CHK_RECAST_GEOMETRY`).
   - **Geometry:** For same-storage recast, require `src_pt.byte_size == dst_pt.byte_size` and `dst_pt.align <= src_pt.align` (else `CHK_RECAST_GEOMETRY`).
   - **Padding & bit validity ($O(1)$ flag checks):**
     - If `src_pt != dst_pt`, require `(src_pt.flags & TYF_NO_PADDING) != 0` (`CHK_RECAST_PADDING`).
     - Shared recast: require `(dst_pt.flags & TYF_ALL_BITS_VALID) != 0` (unless `src_pt == dst_pt`) -> else `CHK_RECAST_INVALID_BITS`.
     - Immediate mutable recast: require `(src_pt.flags & TYF_ALL_BITS_VALID) != 0 && (dst_pt.flags & TYF_ALL_BITS_VALID) != 0` AND `src_domain_mask == 0` -> else `CHK_RECAST_INVALID_BITS`.
     - Deferred establishment (`RECAST_FLAG_DEFERRED`): mark target loan pending; reject whole-`T` reads/calls/returns until all fields written, and enforce source validity on loan end (`CHK_RECAST_AUTHORITY`).
   - **Loan lineage:** Allocate child loan `clid` from `plid` (M5 rules: suspend parent on mutable recast, inherit `loan_root`, `loan_origin_param`, `domain_mask`).
2. **`check_byte_view_inst` (`OP_BYTE_VIEW_EST`):**
   - Require `(src_ty.flags & TYF_NO_PADDING) != 0` (`CHK_RECAST_PADDING`).
   - For mutable view (`ACCESS_MUT`): require `(src_ty.flags & TYF_ALL_BITS_VALID) != 0` and no active domain predicates on source (`CHK_RECAST_INVALID_BITS`).
   - `BV_WHOLE_REPR`: require both `S` and `T` have `TYF_NO_PADDING | TYF_ALL_BITS_VALID`, `T.byte_size > 0`, `S.byte_size % T.byte_size == 0`, `T.align <= S.align` (`CHK_RECAST_GEOMETRY`), and `len * S.byte_size / T.byte_size <= u64::MAX`.
   - `BV_REPR_BYTES`: require dominating `src_extent`, prove `start <= end`, `end <= src_extent`, `elem.byte_size > 0`, `(end - start) % elem.byte_size == 0` (`CHK_BYTE_VIEW_BOUNDS`), and `(elem.flags & (TYF_NO_PADDING | TYF_ALL_BITS_VALID)) == (TYF_NO_PADDING | TYF_ALL_BITS_VALID)` (`CHK_RECAST_INVALID_BITS`).
   - Bind exact `cs.slice_len_val[dst_hdr]` (`src.byte_size` or `(end - start) / elem.byte_size`).
3. **`check_wire_inst` (`OP_WIRE_LOAD` / `OP_WIRE_STORE`):**
   - Require dominating `OP_SLICE_LEN` on the identical byte-view place (`len_val = cs.slice_len_val[slot] > 0`).
   - Prove `offset_lo_neg == 0` AND `width <= len_lo` AND `offset_hi <= len_lo - width` (or relational `offset + width <= len`) -> else `CHK_BYTE_VIEW_BOUNDS`.
   - For `OP_WIRE_STORE`, require `ACCESS_MUT` and no conflicting loans (`CHK_BORROW_CONFLICT`).
   - For `FPLAN_INT_AT` writes, prove value interval fits `[min(stored_width), max(stored_width)]` -> else `CHK_WIRE_DECODE_TOTALITY`.

### 3.5 `pass4_emit/emit.omg` (x86-64 Codegen)
- **`OP_RECAST`:** Zero-copy 8-byte pointer copy (`mov rax, [rbp - src_off]; mov [rbp - dst_off], rax`). For `RECAST_FLAG_ARR_TO_SLICE`, store `(lea ptr, N)` into the 16-byte slice header; for `RECAST_FLAG_SLICE_TO_ARR`, copy only the 8-byte `ptr` word from `[rbp - slice_hdr_off]`.
- **`OP_BYTE_VIEW_EST`:** Zero-copy 16-byte slice header `(ptr, len)` (`lea rax, [rbp - src_off]`, `mov [rbp - hdr_off], rax`, `mov [rbp - hdr_off + 8], rdx`). For `BV_REPR_BYTES`, `add rax, start` and `rdx = (end - start) / elem_stride`.
- **`OP_WIRE_LOAD` (x86-64 native LE; unaligned loads legal):**
  - Load `rcx = [rbp - slice_hdr_off]` (base ptr), `rdx = [rbp - off_val_off]` (byte offset).
  - Load raw unsigned width from `[rcx + rdx]`:
    - 1B: `movzx eax, byte [rcx + rdx]` (`0F B6 04 11`)
    - 2B: `movzx eax, word [rcx + rdx]` (`0F B7 04 11`)
    - 4B: `mov eax, dword [rcx + rdx]` (`8B 04 11`)
    - 8B: `mov rax, qword [rcx + rdx]` (`48 8B 04 11`)
  - If `byte_order == BYTE_ORDER_BE`:
    - 2B: `rol ax, 8` (`66 C1 C0 08`) *(never `bswap ax`, which is undefined on 16-bit x86-64)*
    - 4B: `bswap eax` (`0F C8`)
    - 8B: `bswap rax` (`48 0F C8`)
  - If signed carrier (`TYF_SIGNED`), sign-extend *after* byte-swap (`movsx rax, al/ax` or `movsxd rax, eax`).
- **`OP_WIRE_STORE`:**
  - Load `rax = val`, `rcx = [rbp - slice_hdr_off]`, `rdx = offset`.
  - If `byte_order == BYTE_ORDER_BE`, emit `rol ax, 8` (`66 C1 C0 08`) for 2B, `bswap eax` (`0F C8`) for 4B, or `bswap rax` (`48 0F C8`) for 8B.
  - Store to `[rcx + rdx]`: 1B `88 04 11`, 2B `66 89 04 11`, 4B `89 04 11`, 8B `48 89 04 11`.
- **`OP_BITS_EXTRACT` / `OP_BITS_INSERT`:** Emit `shr rax, dst_lsb; and rax, mask` (extract) and `and rdx, ~shifted_mask; shl rax, dst_lsb; or rdx, rax` (insert).
- **`OP_ALIGN_OF_LOC`:** Emit `mov rax, known_align` (constant immediate when statically resolved).

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | Explicit `LayoutPlan` (`CLayout` vs `PackedLayout`) & queries | `data Pair { a: u8; b: u32; }` -> `size_of::<CLayout<Pair>>() == 8`, `align_of == 4`; `size_of::<PackedLayout<Pair>>() == 5`, `align_of == 1` | Custom `FixedLayout` returning overlapping field offsets or missing a field -> `CHK_LAYOUT_PLAN_INVALID` |
| **T2** | `recast`: zero-copy valid vs padding exposure | `@PackedPair as @[u8; 5]` (no padding) reads exact 5 bytes; `@bits as @f32` (`u32` <-> `f32`) | `@CLayout<Pair> as @[u8; 8]` (3 bytes of internal padding after `a: u8`) -> `CHK_RECAST_PADDING` |
| **T3** | `recast`: target bit validity (`TYF_ALL_BITS_VALID`) | `@raw_u32_bytes as @u32` (`[u8; 4]` -> `u32`, all bits valid) | `@raw_byte as @bool` (`[u8; 1]` -> `bool`) or `@raw8 as @MySum` -> `CHK_RECAST_INVALID_BITS` |
| **T4** | `recast`: alignment & size compatibility | `@Aligned8Rec as @Aligned4Rec` (same size `8`, `4 <= 8`) | `@Aligned4Rec as @Aligned8Rec` (`8 > 4`) or size `8` as size `4` -> `CHK_RECAST_GEOMETRY` |
| **T5** | `recast`: slice <-> fixed-array reference | `@arr as @[u8]` and `@slice[0..16] as @[u8; 16]` (proved `len == 16`) | `@slice as @[u8; 16]` without proving `len == 16` -> `CHK_RECAST_GEOMETRY` |
| **T6** | `recast`: access authority & mutable handback | `@mutable u32 as @mutable [u8; 4]`, write bytes, end loan, read `u32` | (a) `@u32 as @mutable u32` -> `CHK_RECAST_AUTHORITY`; (b) `@mutable bool as @mutable [u8; 1]` -> `CHK_RECAST_INVALID_BITS` |
| **T7** | `byte_view`: shared read vs padding exposure | Establish `@[u8]` over `[u32; 4]` (16 bytes, `TYF_NO_PADDING`), read byte `15` | Establish `@[u8]` over `{ a: u8; b: u64; }` (7 padding bytes) -> `CHK_RECAST_PADDING` |
| **T8** | `byte_view`: mutable write vs invalid bits / domain | Establish `@mutable [u8]` over `[u32; 2]`, write byte `0 = 0x7F`, observe updated `u32` | Establish `@mutable [u8]` over `[bool; 4]` or domain-qualified `Port in ValidPort` -> `CHK_RECAST_INVALID_BITS` |
| **T9** | Wire codec: LE & BE `u16`/`u32`/`u64` + bounds | Encode `0x1234u16`, `0x12345678u32`, `0x0102030405060708u64` in BE (`rol ax, 8` / `bswap`) & LE, decode back with exact native/Psi agreement | Read `u32` at `offset = len - 2` (`offset + 4 > len`) -> `CHK_BYTE_VIEW_BOUNDS`; narrowing `IntegerAt` write without fit proof -> `CHK_WIRE_DECODE_TOTALITY` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA `LayoutPlanTable`:** All plan metadata (`[u16; 64]`, `[u64; 64]`) and entries (`[u16; 256]`, `[u64; 256]`) are flat 1D arrays with ZII sentinel `0` and zero nested structs or multidimensional arrays.
2. **$O(1)$ layout & recast checks:** `TYF_NO_PADDING` and `TYF_ALL_BITS_VALID` are precomputed once per `TypeEntry` during Pass 1 `resolve_layouts`. Pass 3 `check_recast_inst` and `check_byte_view_inst` perform single-instruction bitmask tests with zero recursive type traversals.
3. **Strict 2-state loops + explicit bounds:** `resolve_layouts`, `LayoutPlan` coverage/overlap validation (`plan_idx < 64`, `entry_idx < 256`), and `#N` uniqueness checks use 2-state tail-recursive loops (`walk` <-> `step`) calling standalone acyclic helpers so `source-rust` discharges array bounds in $O(1)$.
4. **Zero `CfgStates` bloat:** Pass `@LayoutPlanTable` by reference; recast and byte-view checking reuse existing M5 loan slots and M3 `slice_len_val` / interval tables, adding **0** bytes to `CfgStates`.
