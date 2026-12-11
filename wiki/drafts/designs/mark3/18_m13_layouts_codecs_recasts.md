# MARK III Milestone 13 Blueprint: Layouts, Wire `codecs`, `recasts`, and `byte_views`

**Builds on:** M2 (`07_tier1_blueprints.md` — `TypeEntry`, `resolve_layouts`, `align_up`), M5 (`10_m5_ownership_loans_lifetimes.md` — per-field NLL loans, reborrow lineage, `[linear]`/`[copy]`), M9 (`14_m9_domains_and_cleanup.md` — `domain_mask`, invariant windows), M12 (`17_m12_resources_and_authority.md` — `AccessPolicyTable`, `OBS_*`, `OP_EXTENT_MERGE = 75`, `CHK_WORK_BOUND_EXCEEDED = 69`).  
**Governing Spec:** `wiki/spec/layouts/plans.md`, `wiki/spec/layouts/codecs.md`, `wiki/spec/layouts/recasts.md`, `wiki/spec/terminal-psi/byte_views.md`.

---

## 1. Spec Rules Summary

### 1.1 Layout Plans (`wiki/spec/layouts/plans.md`)
- **Library-authored representation families (`#policy-evaluation-and-schema`, `#representation-applications`):** `data` defines fields and invariants, never a default storage layout; Omega has no `[packed]`, `#[repr(...)]`, or `data Value in Policy`. Fixed storage uses `LayoutStorage<Value, Policy>`, where `Policy` implements `FixedLayout<Value>` (`machine plan(schema: Schema, target: LayoutTarget) -> LayoutPlan reaches none terminates;`). Libraries expose transparent generic aliases like `public data CLayout<Value> = LayoutStorage<Value, CAbiPolicy<Value>>;` and `public data PackedLayout<Value> = LayoutStorage<Value, PackedPolicy<Value>>;`.
- **Home-layout realization (`#home-layout-realization`):** Default storage may pack fields or remove tags/storage while preserving semantics, layout queries, recasts, and ABI contracts.
- **Closed placement vocabulary (`#placement-vocabulary`):** `FieldPlan` variants are `At(offset)`, `Bits(container, container_width, destination_lsb, source_lsb, width)`, `Varint(tag)`, and `LengthPrefixed(tag)`. Entries use compiler-issued schema keys. Whole integer fields use declared width/signedness; narrowing needs a checked cast. `Bits` fragments must tile the field's exact bit width.
- **Validation & demand-driven formation (`#validation-and-identity`, `#layout-demand-and-validation`):** The compiler validates layouts on demand: field coverage, bounded sizes/offsets/alignments, non-overlapping destinations (outside overlays), exact bit tiling, and acyclicity. Optional `#N` field/case numbers and `retired #N;` are all-or-nothing per scope.
- **Queries (`#size-and-alignment-queries`):** `size_of::<Value>()` and `align_of::<Value>()` return `u64` for the selected target and validated layout (including padding; erased fields add 0 bytes; dynamic/proof-only types fail). `align_of(value)` reads live storage alignment.

### 1.2 Wire `codecs` (`wiki/spec/layouts/codecs.md`)
- **Ordinary checked library requirements (`#representation-conversions`, `#unknown-members-and-remainder-custody`):** Encoding/decoding use explicit library implementations of `Encode<Policy, Value>`, `StrictDecode<Policy, Value>`, `ProjectingDecode<Policy, Value>`, `PreservingDecode<Policy, Value>`, and `TryFrom<Source, Destination, Error>` / `Representation<...>` from `{omega}/language/core/wire/wire.omg` and `representation.omg`.
- **Fail-closed decoding & fixed endianness (`#boundary-establishment`, `#compact-binary-policy`):** Raw bytes never count as a valid `Value` unchecked. Fixed-endian (`le`/`be`) wire loads/stores need proved bounds (`offset + width <= length`). Fallible decoders return `DecodeResult<Value>` (`Invalid = 0`, `Sound(value) = 1`); infallible `From` needs a totality proof. `compact_binary` uses minimal LEB128 (zigzag for signed), `0`/`1` for `bool`, and length-delimited nested records, rejecting truncated, noncanonical, or out-of-range inputs.

### 1.3 `recasts` (`wiki/spec/layouts/recasts.md`)
- **Zero-copy borrowed reinterpretation (`#shared-and-mutable-views`):** `@source as @Target` and `@mutable source as @mutable Target` reborrow the same backing storage under a new type, preserving address, access authority, provenance, domain `access` policies, and lifetime. Scalar `bits as f32` is not an aggregate bit-cast.
- **Fail-closed soundness conditions:**
  1. **Geometry:** Matching `byte_size` (or `source_stride % destination_stride == 0` with `destination_stride > 0` for unsized views) and `destination.align <= source.align` (or proved `align_of(source) >= destination.align`).
  2. **No padding exposure:** Source needs `TYF_NO_PADDING` whenever target reads bytes outside identical source leaf offsets.
  3. **Bit-pattern validity:** Let `SourceBits` and `TargetBits` be valid bit sets. Shared recasts require `SourceBits => TargetBits` (`Target` has `TYF_ALL_BITS_VALID` or identical/wider leaf validity; `bool`, sums/tags, borrows, and bounded/domain types cannot be raw targets). Immediate mutable recasts require `SourceBits <=> TargetBits` (both `TYF_ALL_BITS_VALID`, no dropped domain/invariant predicates) so writes leave source valid when the loan ends.
  4. **Access authority (`#access-authority-and-concurrent-observation`):** Cannot widen `@` to `@mutable`, bypass `OBS_ATOMIC`/`OBS_EXTERNAL`, drop `AccessPolicyTable` restrictions, or break `[linear]`/`[copy]` ownership.
- **Slices & fixed-array references (`#fixed-extent-view-of-a-slice`):** `@[Element; COUNT] as @[Element]` always succeeds (extent `COUNT`); `@[Element] as @[Element; COUNT]` needs proved `length == COUNT`.
- **Deferred establishment (`#deferred-establishment-on-exclusive-storage-casts`):** An exclusive recast may open an invariant window when target validity is not yet proved; whole-`Target` reads/escapes are forbidden until every field is initialized, and source must be valid at loan end.

### 1.4 `byte_views` (`wiki/spec/terminal-psi/byte_views.md`)
- **Distinct view families (`#values-and-observations`, `#element-typed-slice-views`):** `@[u8]` (unrestricted) / `@mutable [u8]` (affine, exclusive) are raw-byte views; `@[Element]` / `@mutable [Element]` are element-typed slice views. Byte and element counts never mix.
- **Bounds tracking:** `ByteSequenceLength` / `ElementViewLength` read the descriptor; `Read`/`Write` need a dominating length check on the *identical* view with `index < length`; `Subslice` needs `start <= end && end <= length`.
- **View establishment (`#collection-view-establishment`):**
  - Typed storage to `@[u8]` needs `TYF_NO_PADDING` (no padding exposure).
  - Typed storage to `@mutable [u8]` needs `TYF_NO_PADDING | TYF_ALL_BITS_VALID` and no overlapping domain predicates.
  - `WholeRepresentation` (`@[S]` to `@[T]`): both `TYF_NO_PADDING | TYF_ALL_BITS_VALID`, `T.byte_size > 0`, `S.byte_size % T.byte_size == 0`, `T.align <= S.align`, and scaled count fits `u64`.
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
      entry_offset: [u64; 256];     // Byte offset (At) or container offset (Bits)
      entry_width: [u16; 256];      // Fragment width (Bits)
      entry_aux: [u64; 256];        // Packed container width and bit offsets (Bits), or wire tag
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
public const CHK_WIRE_DECODE_TOTALITY: u8 = 76; // Wire decode without a proof of totality or a DecodeResult
```

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- **Zero new reserved keywords:** `LayoutStorage`, `FixedLayout`, `CLayout`, `PackedLayout`, `size_of`, `align_of`, `retired`, and `FieldPlan` variants remain `TOK_IDENT`, matched by `span_eq` or core imports (`{omega}/language/core/memory/layout.omg`, `c_layout.omg`, `wire.omg`).
- Add `TOK_HASH` (`#`) if missing so Pass 1 can parse `#N` field/case numbers and `retired #N;`.

### 3.2 `pass1_index/index.omg`
1. **Stable `#N` identities:** In `scan_data`, parse optional `#N` on fields/cases and `retired #N;` items, enforcing all-or-nothing numbering per scope and uniqueness/disjointness (`CHK_LAYOUT_PLAN_INVALID`).
2. **Representation applications:** Recognize `LayoutStorage<T, Policy>` and transparent aliases (`CLayout<T>`, `PackedLayout<T>`), interning `TYK_LAYOUT_STORAGE` with an entry in `prog.layout_plans`.
3. **Layout plan validation & `resolve_layouts` (2-state topological pass, depth <= 16):**
   - For explicit plans (`CAbiPolicy`, `PackedPolicy`, or evaluated `FixedLayout::plan`), validate each `FieldEntry`: valid schema key, non-overlapping byte/bit intervals within `size_fixed`, power-of-two `align >= 1`, full coverage of non-erased fields, and exact bit tiling for `Bits` fragments (`CHK_LAYOUT_PLAN_INVALID`).
   - Compute `TYF_NO_PADDING` and `TYF_ALL_BITS_VALID` bottom-up on each `TypeEntry`:
     - **Primitives:** `u8..u64`, `i8..i64`, `f32`, `f64`, `TY_ADDRESS`, and `TY_UNIT` get `TYF_NO_PADDING | TYF_ALL_BITS_VALID`. `TY_BOOL`, `TYK_BORROW`, and `TYK_SLICE` get `TYF_NO_PADDING` only (`TYF_ALL_BITS_VALID = 0`). `TY_NEVER` gets `0`.
     - **Arrays `[T; N]`:** Set `byte_size = N * T.byte_size`, `align = T.align`, and copy `TYF_NO_PADDING | TYF_ALL_BITS_VALID` from `T` (setting both when `N == 0`).
     - **Records (`TYK_RECORD` / `TYK_LAYOUT_STORAGE`):** Compute `sum_leaf_bytes = sum(field.byte_size)` over non-erased fields. Set `TYF_NO_PADDING` only when `sum_leaf_bytes == record.byte_size`, every field has `TYF_NO_PADDING`, and `Bits` has no gaps. Set `TYF_ALL_BITS_VALID` only when `TYF_NO_PADDING` holds, every field has `TYF_ALL_BITS_VALID`, and the `data` decl has `req_count == 0` (no data invariant restricting bit patterns).
     - **Sums (`TYK_SUM`):** Fail closed with `TYF_ALL_BITS_VALID = 0` (discriminant tag has invalid patterns) and `TYF_NO_PADDING = 0` (tag/payload padding).

### 3.3 `pass2_lower/lower.omg`
1. **Layout queries:** Lower `size_of::<T>()` and `align_of::<T>()` to `OP_CONST_INT(TY_U64, prog.types[ty].byte_size / align)`, rejecting dynamic or unvalidated plans with `CHK_LAYOUT_PLAN_INVALID`. Lower `align_of(expr)` to `OP_ALIGN_OF_LOC`.
2. **Recasts:** Lower `@x as @Target` and `@mutable x as @mutable Target` to `OP_RECAST`, setting `RECAST_FLAG_ARR_TO_SLICE` (`@[T; N] -> @[T]`), `RECAST_FLAG_SLICE_TO_ARR` (`@[T] -> @[T; N]`), or `RECAST_FLAG_DEFERRED` when an exclusive recast targets a type needing field-wise initialization.
3. **Byte views:** Lower `@arr as @[u8]`, `@mutable arr as @mutable [u8]`, `@rec as @[u8]`, and `EstablishElementView` / `RepresentationBytes` to `OP_BYTE_VIEW_EST`, allocating a 16-byte slice header `Place` and pushing `[start_val, end_val]` to `ir.call_args[]` for `BV_REPR_BYTES`.
4. **Wire codecs & bitfields:** Lower fixed-endian wire helpers (`read_{u,i}{16,32,64}_{le,be}`, `write_{u,i}{16,32,64}_{le,be}`) to `OP_WIRE_LOAD` / `OP_WIRE_STORE` with `BYTE_ORDER_LE` / `BYTE_ORDER_BE`. Lower `LayoutStorage` field accesses through `LayoutPlanTable.entry_offset` (`FPLAN_AT`, using the declared field type) or `OP_BITS_EXTRACT` / `OP_BITS_INSERT` (`FPLAN_BITS`).

### 3.4 `pass3_check/check.omg`
1. **`check_recast_inst` (`OP_RECAST`):**
   - **Authority & access:** Reject with `CHK_RECAST_AUTHORITY` if `dst_access == ACCESS_MUT && src_access != ACCESS_MUT`, if the source has `OBS_ATOMIC` or `OBS_EXTERNAL` without a matching target protocol, or if the target drops an active `AccessPolicyTable` restriction. Preserve `[linear]` ownership.
   - **Slice <-> array:** `RECAST_FLAG_ARR_TO_SLICE` sets `cs.slice_len_val[dst] = src_ty.array_len`. `RECAST_FLAG_SLICE_TO_ARR` requires a dominating `slice_len_val` proved `lo == N && hi == N` (`CHK_RECAST_GEOMETRY`).
   - **Geometry:** Same-storage recasts require `src_pt.byte_size == dst_pt.byte_size` and `dst_pt.align <= src_pt.align` (else `CHK_RECAST_GEOMETRY`).
   - **Padding & bit validity ($O(1)$ flag checks):**
     - When `src_pt != dst_pt`, require `(src_pt.flags & TYF_NO_PADDING) != 0` (`CHK_RECAST_PADDING`).
     - Shared recasts require `(dst_pt.flags & TYF_ALL_BITS_VALID) != 0` unless `src_pt == dst_pt` (else `CHK_RECAST_INVALID_BITS`).
     - Immediate mutable recasts require `(src_pt.flags & TYF_ALL_BITS_VALID) != 0 && (dst_pt.flags & TYF_ALL_BITS_VALID) != 0` and `src_domain_mask == 0` (else `CHK_RECAST_INVALID_BITS`).
     - Deferred establishment (`RECAST_FLAG_DEFERRED`) marks the target loan pending, rejects whole-`T` reads, calls, and returns until every field is written, and requires source validity when the loan ends (`CHK_RECAST_AUTHORITY`).
   - **Loan lineage:** Allocate child loan `clid` from `plid` using M5 rules (suspend the parent on a mutable recast; inherit `loan_root`, `loan_origin_param`, and `domain_mask`).
2. **`check_byte_view_inst` (`OP_BYTE_VIEW_EST`):**
   - Require `(src_ty.flags & TYF_NO_PADDING) != 0` (`CHK_RECAST_PADDING`).
   - For a mutable view (`ACCESS_MUT`), require `(src_ty.flags & TYF_ALL_BITS_VALID) != 0` and no active domain predicates on the source (`CHK_RECAST_INVALID_BITS`).
   - `BV_WHOLE_REPR` requires both `S` and `T` to have `TYF_NO_PADDING | TYF_ALL_BITS_VALID`, `T.byte_size > 0`, `S.byte_size % T.byte_size == 0`, `T.align <= S.align` (`CHK_RECAST_GEOMETRY`), and `len * S.byte_size / T.byte_size <= u64::MAX`.
   - `BV_REPR_BYTES` requires a dominating `src_extent`, proves `start <= end`, `end <= src_extent`, `elem.byte_size > 0`, and `(end - start) % elem.byte_size == 0` (`CHK_BYTE_VIEW_BOUNDS`), and checks `(elem.flags & (TYF_NO_PADDING | TYF_ALL_BITS_VALID)) == (TYF_NO_PADDING | TYF_ALL_BITS_VALID)` (`CHK_RECAST_INVALID_BITS`).
   - Bind exact `cs.slice_len_val[dst_hdr]` (`src.byte_size` or `(end - start) / elem.byte_size`).
3. **`check_wire_inst` (`OP_WIRE_LOAD` / `OP_WIRE_STORE`):**
   - Require a dominating `OP_SLICE_LEN` on the identical byte-view place (`len_val = cs.slice_len_val[slot] > 0`).
   - Prove `offset_lo_neg == 0`, `width <= len_lo`, and `offset_hi <= len_lo - width` (or relational `offset + width <= len`), or reject with `CHK_BYTE_VIEW_BOUNDS`.
   - `OP_WIRE_STORE` requires `ACCESS_MUT` and no conflicting loans (`CHK_BORROW_CONFLICT`).
   - Narrowing uses ordinary checked integer casts (for example, casting to `i8` requires proving the operand is in −128..=127).

### 3.5 `pass4_emit/emit.omg` (x86-64 Codegen)
- **`OP_RECAST`:** Zero-copy 8-byte pointer copy (`mov rax, [rbp - src_off]; mov [rbp - dst_off], rax`). For `RECAST_FLAG_ARR_TO_SLICE`, store `(lea ptr, N)` into the 16-byte slice header; for `RECAST_FLAG_SLICE_TO_ARR`, copy only the 8-byte `ptr` word from `[rbp - slice_hdr_off]`.
- **`OP_BYTE_VIEW_EST`:** Zero-copy 16-byte slice header `(ptr, len)` (`lea rax, [rbp - src_off]`, `mov [rbp - hdr_off], rax`, `mov [rbp - hdr_off + 8], rdx`). For `BV_REPR_BYTES`, emit `add rax, start` and `rdx = (end - start) / elem_stride`.
- **`OP_WIRE_LOAD` (x86-64 native LE; unaligned loads legal):**
  - Load `rcx = [rbp - slice_hdr_off]` (base ptr) and `rdx = [rbp - off_val_off]` (byte offset).
  - Load the raw unsigned width from `[rcx + rdx]`:
    - 1B: `movzx eax, byte [rcx + rdx]` (`0F B6 04 11`)
    - 2B: `movzx eax, word [rcx + rdx]` (`0F B7 04 11`)
    - 4B: `mov eax, dword [rcx + rdx]` (`8B 04 11`)
    - 8B: `mov rax, qword [rcx + rdx]` (`48 8B 04 11`)
  - When `byte_order == BYTE_ORDER_BE`:
    - 2B: `rol ax, 8` (`66 C1 C0 08`) *(never `bswap ax`, which is undefined on 16-bit x86-64)*
    - 4B: `bswap eax` (`0F C8`)
    - 8B: `bswap rax` (`48 0F C8`)
  - For a signed type (`TYF_SIGNED`), sign-extend *after* the byte-swap (`movsx rax, al/ax` or `movsxd rax, eax`).
- **`OP_WIRE_STORE`:**
  - Load `rax = val`, `rcx = [rbp - slice_hdr_off]`, and `rdx = offset`.
  - When `byte_order == BYTE_ORDER_BE`, emit `rol ax, 8` (`66 C1 C0 08`) for 2B, `bswap eax` (`0F C8`) for 4B, or `bswap rax` (`48 0F C8`) for 8B.
  - Store to `[rcx + rdx]`: 1B `88 04 11`, 2B `66 89 04 11`, 4B `89 04 11`, 8B `48 89 04 11`.
- **`OP_BITS_EXTRACT` / `OP_BITS_INSERT`:** Emit `shr rax, dst_lsb; and rax, mask` to extract, and `and rdx, ~shifted_mask; shl rax, dst_lsb; or rdx, rax` to insert.
- **`OP_ALIGN_OF_LOC`:** Emit `mov rax, known_align` (constant immediate when statically known).

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | Explicit `LayoutPlan` (`CLayout` vs `PackedLayout`) & queries | `data Pair { a: u8; b: u32; }` gives `size_of::<CLayout<Pair>>() == 8`, `align_of == 4`; `size_of::<PackedLayout<Pair>>() == 5`, `align_of == 1` | Custom `FixedLayout` with overlapping field offsets or a missing field fails with `CHK_LAYOUT_PLAN_INVALID` |
| **T2** | `recast`: zero-copy valid vs padding exposure | `@PackedPair as @[u8; 5]` (no padding) reads 5 bytes; `@bits as @f32` (`u32` <-> `f32`) | `@CLayout<Pair> as @[u8; 8]` (3 bytes of padding after `a: u8`) fails with `CHK_RECAST_PADDING` |
| **T3** | `recast`: target bit validity (`TYF_ALL_BITS_VALID`) | `@raw_u32_bytes as @u32` (`[u8; 4]` to `u32`, all bits valid) | `@raw_byte as @bool` (`[u8; 1]` to `bool`) or `@raw8 as @MySum` fails with `CHK_RECAST_INVALID_BITS` |
| **T4** | `recast`: alignment & size compatibility | `@Aligned8Rec as @Aligned4Rec` (same size `8`, `4 <= 8`) | `@Aligned4Rec as @Aligned8Rec` (`8 > 4`) or size `8` as size `4` fails with `CHK_RECAST_GEOMETRY` |
| **T5** | `recast`: slice <-> fixed-array reference | `@arr as @[u8]` and `@slice[0..16] as @[u8; 16]` (proved `len == 16`) | `@slice as @[u8; 16]` without proving `len == 16` fails with `CHK_RECAST_GEOMETRY` |
| **T6** | `recast`: access authority & mutable handback | `@mutable u32 as @mutable [u8; 4]`, write bytes, end loan, read `u32` | (a) `@u32 as @mutable u32` fails with `CHK_RECAST_AUTHORITY`; (b) `@mutable bool as @mutable [u8; 1]` fails with `CHK_RECAST_INVALID_BITS` |
| **T7** | `byte_view`: shared read vs padding exposure | Form `@[u8]` over `[u32; 4]` (16 bytes, `TYF_NO_PADDING`), read byte `15` | Forming `@[u8]` over `{ a: u8; b: u64; }` (7 padding bytes) fails with `CHK_RECAST_PADDING` |
| **T8** | `byte_view`: mutable write vs invalid bits / domain | Form `@mutable [u8]` over `[u32; 2]`, write byte `0 = 0x7F`, read updated `u32` | Forming `@mutable [u8]` over `[bool; 4]` or domain-qualified `Port in ValidPort` fails with `CHK_RECAST_INVALID_BITS` |
| **T9** | Wire codec: LE & BE `u16`/`u32`/`u64` + bounds | Encode `0x1234u16`, `0x12345678u32`, `0x0102030405060708u64` in BE (`rol ax, 8` / `bswap`) & LE, decode back with native/Psi agreement | Reading `u32` at `offset = len - 2` (`offset + 4 > len`) fails with `CHK_BYTE_VIEW_BOUNDS`; converting 200 to `i8` fails the integer cast check |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA `LayoutPlanTable`:** Plan metadata (`[u16; 64]`, `[u64; 64]`) and entries (`[u16; 256]`, `[u64; 256]`) live in flat 1D arrays with ZII sentinel `0` and no nested structs or multidimensional arrays.
2. **$O(1)$ layout & recast checks:** Pass 1 `resolve_layouts` precomputes `TYF_NO_PADDING` and `TYF_ALL_BITS_VALID` once per `TypeEntry`. Pass 3 `check_recast_inst` and `check_byte_view_inst` check bitmasks in one instruction with no recursive type traversals.
3. **Strict 2-state loops + explicit bounds:** `resolve_layouts`, `LayoutPlan` coverage/overlap checks (`plan_idx < 64`, `entry_idx < 256`), and `#N` uniqueness checks use 2-state tail-recursive loops (`walk` <-> `step`) calling standalone acyclic helpers so `source-rust` proves array bounds in $O(1)$.
4. **Zero `CfgStates` bloat:** Pass `@LayoutPlanTable` by reference; recast and byte-view checks reuse M5 loan slots and M3 `slice_len_val` / interval tables, adding **0** bytes to `CfgStates`.
