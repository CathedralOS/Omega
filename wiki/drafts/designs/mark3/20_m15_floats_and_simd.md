# M15 Engineering Blueprint — IEEE 754 Floating-Point (`f32`/`f64`) & Fixed-Width SIMD

## 1. Exact Specification Requirements

### 1.1 IEEE 754 Floating-Point (`wiki/spec/language/numeric_values.md`)
- **Permanent formats** (`f32` = IEEE binary32, `f64` = IEEE binary64; independent of host hardware/software):
  - `f32`: radix 2, precision 24 (23 fraction + implicit 1), 8-bit exponent (`-126..=127` normal, `-149` min subnormal), 4 bytes, align 4, `COPY_COPY`, `TYF_NO_PADDING | TYF_ALL_BITS_VALID`.
    - Canonical constants: `min = 0xFF7F_FFFF`, `max = 0x7F7F_FFFF`, `+inf = 0x7F80_0000`, `-inf = 0xFF80_0000`, `quiet_nan = 0x7FC0_0000`, `+0.0 = 0x0000_0000`, `-0.0 = 0x8000_0000`, `epsilon = 0x3400_0000`.
  - `f64`: radix 2, precision 53 (52 fraction + implicit 1), 11-bit exponent (`-1022..=1023` normal, `-1074` min subnormal), 8 bytes, align 8, `COPY_COPY`, `TYF_NO_PADDING | TYF_ALL_BITS_VALID`.
    - Canonical constants: `min = 0xFFEF_FFFF_FFFF_FFFF`, `max = 0x7FEF_FFFF_FFFF_FFFF`, `+inf = 0x7FF0_0000_0000_0000`, `-inf = 0xFFF0_0000_0000_0000`, `quiet_nan = 0x7FF8_0000_0000_0000`, `+0.0 = 0x0`, `-0.0 = 0x8000_0000_0000_0000`.
- **Literals & landing**:
  - Decimal (`3.14`, `0.5`, `1_000.25`) and scientific (`1e-5`, `1.5e+2`) literals, optional `f32`/`f64` suffix (`3.14f32`, `2.5f64`, `1e3f64`).
  - Anonymous decimal literals round **once** (round-to-nearest-ties-to-even) to their destination `f32` or `f64`. Suffixed literals keep their format and reject incompatible destinations. Landed `f32` and `f64` **never** implicitly convert to one another or to integers.
- **Rounding, contraction & control state**:
  - Default mode: round-to-nearest-ties-to-even, gradual underflow (no FTZ/DAZ), hardware exceptions masked.
  - **No implicit FMA contraction**: `round(round(a * b) + c)` must never be contracted to `round(a * b + c)`. Explicit FMA is a separate operation (`NearestIeeeFloatFusedMultiplyAdd`).
- **IEEE comparisons**:
  - Ordered relations (`<`, `<=`, `>`, `>=`) and `==` return `false` when either operand is NaN; `!=` returns `true` on NaN.
  - `-0.0 == +0.0` is `true`.
  - **Soundness rule**: integer order complements (`!(a < b) => a >= b`) and unconditional `x == x => true` folding are **forbidden** on floats.
- **Value qualifications & policies**:
  - `Finite` domain excludes NaN and `±Inf`; finite float ranges imply `Finite`.
  - `Unqualified`: quiet IEEE semantics (permits NaN/Inf).
  - `Trapping`: traps (`CRASH_TRAP`) if the semantic result is NaN or `±Inf` (including propagation from an operand); requires `crashes Trap` ceiling.
  - `Saturating`: clamps finite-operand magnitude overflow to `±MAX_FINITE`; does **not** repair invalid operations (`0/0`, `Inf - Inf`) or division by `±0.0`.
  - `Wrapping`: **forbidden** on floats (no modular overflow meaning). Suffixed policy operators (`+%`, `+|`, `+!`, etc.) are also forbidden on floats.
- **Conversions**:
  - `f32 <-> f64`: total (`f32 -> f64` exact, `f64 -> f32` round-to-nearest-even; preserves `±0.0`, `±Inf`, NaN).
  - `int -> f32/f64`: total, round-to-nearest-even.
  - `f32/f64 -> int`: rounds toward zero (truncation).
    - Unqualified: requires **proven `Finite`** AND **proven truncated value in destination integer range** (fail-closed otherwise).
    - `Trapping`: traps on NaN, Inf, or out-of-range.
    - `Saturating`: clamps to `[dst_min, dst_max]` and maps NaN to `0`.
    - `Wrapping`: forbidden.
  - Representation views (`|float|::to_bits`, `|float|::from_bits`): exact bit preservation without quieting sNaN or canonicalizing payloads (`ScalarRepresentationView`).

### 1.2 Fixed-Width SIMD (`wiki/spec/language/simd.md` + `encoding.md` tags 142–143)
- **Type model**: fixed lane count `N` + scalar lane type `T` are part of the static type (`Simd<T, N>`, up to 128 bits: `u8x16`/`i8x16`, `u16x8`/`i16x8`, `u32x4`/`i32x4`, `u64x2`/`i64x2`, `f32x4`, `f64x2`). Lane 0 is the first element in memory. Psi and native execution must agree per lane.
- **Packed integer ops** (`simd.md` + `encoding.md` tags 142/143):
  - Wrapping add/sub at lane width (`u8x16`, `i16x8`, `i32x4`, `u32x4`).
  - `min_i16x8` (signed 16-bit lane minimum), `gt_mask_i16x8` (`-1` if `lhs > rhs` else `0`), 128-bit `bit_and` and `bit_andnot` (`(!lhs) & rhs`), `abs_wrap_i16x8` (`-32768` wraps to `-32768`).
  - Arithmetic right shift by constant `count < elem_bits` (`0..=15` for `i16x8`).
  - Fixed two-input shuffle with constant lane indices in `0..2*N` (`0..7` left, `8..15` right for 8-lane vectors).
  - Widening `u8 -> i16` (4-byte or 8-byte), saturating narrowing `i16 -> u8` (`<0 -> 0`, `>255 -> 255`), splat / constant vector, horizontal reduction (`reduce_add`).
- **Packed float ops**: `f32x4` and `f64x2` lane-wise `+`, `-`, `*`, `/`, splat, shuffle, extract/insert.
- **Memory & alignment**:
  - Load requires shared borrow covering exact declared byte extent; store requires exclusive (`@mutable`) borrow covering exact declared byte extent.
  - Edge-safe: 4-byte / 8-byte loads/stores access only their declared extent without overreading 16 bytes.
  - **Aligned** load/store requires proven 16-byte alignment (`CHK_SIMD_ALIGN`); unaligned load/store and lane ops require no special alignment.

---

## 2. File-by-File Compiler Architecture (New `source/` Layout)

### 2.1 `source/subsystems/source/lexer.omg`
- Add `public const TOK_FLOAT: u16 = 5;` (immediately after `TOK_TICK_IDENT = 4`).
- Add float suffix constants: `FLT_SUF_NONE = 0`, `FLT_SUF_F32 = 1`, `FLT_SUF_F64 = 2`.
- Add `public data ParsedFloat [copy] { bits: u64; is_f64: u8; suf_kind: u8; ok: bool; }`.
- In `check_int`:
  - **Disambiguation**: only enter `check_float` on `.` (`46`) when `idx + 1 < src.length && is_digit(src[idx + 1])` (prevents consuming `..` range tokens like `0..10` or method/field `.0` on non-decimal radix). Also enter `check_float` on `e`/`E` (`101`/`69`) when not in `0x`/`0b`/`0o` radix (allowing optional `+`/`-` followed by >= 1 decimal digit).
  - Validate optional trailing `f32`/`f64` suffix; emit `TOK_FLOAT`. Reject malformed exponents (`1e`, `1e+`) or multiple dots (`1.2.3`) fail-closed (`ok = false`).
- Add `public machine parse_float_span(src: @[u8], start: u64, len: u64, want_f64: bool) -> ParsedFloat`:
  - Pure integer decimal-to-IEEE-754 converter (mantissa `u64` up to 19 decimal digits + base-10 exponent `i32`, exact round-to-nearest-ties-to-even via bounded power-of-10 scaling and guard/round/sticky bits). Zero dependency on host floats, so self-hosting is bit-identical across all hosts.

### 2.2 `source/subsystems/compiler/foundation/program.omg`
- Note: `TY_F32 = 25` and `TY_F64 = 26` are **already** pre-seeded in `seed_builtin_types` with `bit_width: 32/64, byte_size: 4/8, align: 4/8, COPY_COPY, TYF_NO_PADDING | TYF_ALL_BITS_VALID`.
- Add `public const TYK_SIMD: u8 = 11;` (interned in existing `prog.types[27..=255]`: `elem_ty = lane scalar TypeId`, `array_len = lane count N`, `bit_width = elem_bits * N`, `byte_size = elem_bytes * N`, `align = byte_size` capped at 16, `copy_kind = COPY_COPY`, `layout_flags = TYF_NO_PADDING | TYF_ALL_BITS_VALID`).
- Add 9 new `CHK_*` diagnostic codes (continuing after `CHK_WIRE_DECODE_TOTALITY = 76` / `cli.omg` `77..79` -> use `80..=88` or check `cli.omg` to avoid any collision):
  - `CHK_FLOAT_WRAP_FORBIDDEN`
  - `CHK_FLOAT_NOT_FINITE`
  - `CHK_FLOAT_INT_RANGE`
  - `CHK_FLOAT_DIV_ZERO`
  - `CHK_FLOAT_TYPE_MISMATCH`
  - `CHK_SIMD_LANE_OOB`
  - `CHK_SIMD_SHAPE_MISMATCH`
  - `CHK_SIMD_ALIGN`
  - `CHK_SIMD_ACCESS_BOUNDS`
- **`Finite` domain note**: Keep `DOM_FIRST_USER_BIT = 4` unchanged to avoid breaking M9 tests; recognize `Finite` as a built-in float value domain via `prog.finite_domain_bit: u8` (1 byte, zero loop changes).

### 2.3 `source/subsystems/compiler/foundation/flat_ir.omg`
- Add `public const TY_SIMD_BASE: u16 = 4000;` (`4000 + prog.types[] TypeId`, mirroring `TY_LAYOUT_BASE = 3000`).
- Add helpers: `is_float_type(ty: u16) -> bool`, `is_simd_type(ty: u16) -> bool`, `simd_tid(ty: u16) -> u64`.
- Add 17 new `OP_*` opcodes (continuing after `OP_ALIGN_OF_LOC = 87`, **zero new arrays in `FlatIR`**):
  - `OP_CONST_FLOAT = 88`: `dst = ValId`, `type_id = TY_F32|TY_F64`, `imm = exact IEEE bits (u32 zero-ext or u64)`.
  - `OP_FADD = 89`, `OP_FSUB = 90`, `OP_FMUL = 91`, `OP_FDIV = 92`: `dst = ValId`, `arg0 = lhs`, `arg1 = rhs`, `imm = policy (0=Quiet, 2=Saturating, 3=Trapping)`.
  - `OP_FNEG = 93`: `dst = ValId`, `arg0 = src` (IEEE sign-bit XOR, preserves NaN payload).
  - `OP_FFMA = 94`: `dst = ValId`, `arg0 = a`, `arg1 = b`, `imm = c ValId`.
  - `OP_FCMP = 95`: `dst = ValId (TY_BOOL)`, `arg0 = lhs`, `arg1 = rhs`, `imm = FCMP_EQ(0)|NEQ(1)|LT(2)|LE(3)|GT(4)|GE(5)`.
  - `OP_FCVT = 96`: `dst = ValId`, `arg0 = src`, `type_id = dst_ty`, `imm = (cv_kind << 4) | policy` (`cv_kind`: `0=f32<->f64`, `1=int->float`, `2=float->int`, `3=to_bits`, `4=from_bits`).
  - `OP_FCLASS = 97`: `dst = ValId`, `arg0 = src`, `imm = 0(is_nan)|1(is_finite)|2(is_inf)|3(classify)`.
  - `OP_SIMD_SPLAT = 98`: `dst = ValId (TY_SIMD_*)`, `arg0 = scalar ValId`.
  - `OP_SIMD_LOAD = 99`: `dst = ValId (TY_SIMD_*)`, `arg0 = src PlaceId`, `arg1 = byte_off ValId`, `imm = (aligned_flag << 8) | byte_extent`.
  - `OP_SIMD_STORE = 100`: `dst = dst PlaceId`, `arg0 = byte_off ValId`, `arg1 = vec ValId`, `imm = (aligned_flag << 8) | byte_extent`.
  - `OP_SIMD_BINOP = 101`: `dst = ValId`, `arg0 = lhs`, `arg1 = rhs`, `imm = SIMD_BIN_*` (`0=ADD_WRAP, 1=SUB_WRAP, 2=MIN_S16, 3=GT_S16, 4=BIT_AND, 5=BIT_ANDNOT, 6=FADD, 7=FSUB, 8=FMUL, 9=FDIV`).
  - `OP_SIMD_UNOP = 102`: `dst = ValId`, `arg0 = src`, `imm = (SIMD_UN_* << 8) | param` (`0=SAR_IMM, 1=WIDEN_U8_I16, 2=NARROW_SAT_I16_U8, 3=ABS_WRAP_I16, 4=REDUCE_ADD`).
  - `OP_SIMD_SHUFFLE = 103`: `dst = ValId`, `arg0 = lhs`, `arg1 = rhs`, `imm = packed 8×u8 lane indices in u64`.
  - `OP_SIMD_LANE = 104`: `dst = ValId`, `arg0 = vec`, `arg1 = scalar ValId (for insert) or 0`, `imm = (is_insert << 8) | lane_idx`.

### 2.4 `source/subsystems/compiler/source-to-psi/{index,mono,lower,check}.omg`
- **Pass 1 / 1.5:** Parse `Simd<T, N>` (and shorthands `i16x8`, `u8x16`, `i32x4`, `f32x4`, `f64x2`), validate `T` scalar, `N` power-of-two (`2,4,8,16`), `N * sizeof(T) <= 16`. Intern `TYK_SIMD` into `prog.types[]`. Reject `f32 in Wrapping` / `f64 in Wrapping`.
- **Pass 2:** Lower `TOK_FLOAT`, float `+ - * /` & unary `-`, float comparisons (`OP_FCMP`), `as` casts & float helpers (`|float|::to_bits`, `from_bits`, `is_nan`, `is_finite`, `fma`), and SIMD intrinsics (`Simd::splat`, `load`, `load_aligned`, `store`, `store_aligned`, `add_wrap`, `sub_wrap`, `min`, `gt_mask`, `and`, `andnot`, `shr_arith`, `abs_wrap`, `shuffle`, `widen_i16`, `narrow_sat_u8`, `extract`, `insert`, `reduce_add`, plus packed float `+ - * /`).
- **Pass 3:** Add **only 512 bytes** (`val_flt_flags: [u8; 512]`, reset via `dirty_vals`) to `CheckState` (0 bytes in `CfgStates`!). Enforce all fail-closed float & SIMD rules: no `Wrapping` on floats, `Trapping` requires `CRASH_TRAP`, `Finite` division rejects `0.0`, no integer complement folding on `OP_FCMP`, `is_finite(x)` branch establishes `FLT_KNOWN_FINITE`, unqualified `float -> int` requires proven `Finite` + in-range, SIMD shape matching, shuffle/lane/shift bounds, memory extent bounds, and 16-byte alignment for aligned loads/stores.

### 2.5 `source/subsystems/compiler/psi-to-native/{emit,emit_arm64}.omg`
- **x86-64 SSE2 (`emit.omg`):** `movss`/`movsd`, `addss`/`addsd`, `subss`/`subsd`, `mulss`/`mulsd`, `divss`/`divsd`, sign-bit XOR `OP_FNEG`, NaN-safe `ucomiss`/`ucomisd`, `cvtsi2ss/sd`, `cvttss2si/sd`, `cvtss2sd`, `cvtsd2ss`, `movq`, `Trapping` NaN/Inf `ud2` trap; packed 128-bit `movdqu`/`movdqa`, `paddb`/`paddw`/`paddd`, `psubw`/`psubd`, `pminsw`, `pcmpgtw`, `pand`/`pandn`, `psraw`, `packuswb`, `punpcklbw`, `addps`/`subps`/`mulps`/`divps`, `addpd`/`subpd`/`mulpd`/`divpd`.
- **AArch64 NEON (`emit_arm64.omg`):** Scalar `fadd`/`fsub`/`fmul`/`fdiv`/`fneg`/`fcmp`/`scvtf`/`ucvtf`/`fcvtzs`/`fcvtzu`/`fcvt`/`fmov`, vector NEON `.4s`/`.2d`/`.8h`/`.16b` (`add`, `sub`, `smin`, `cmgt`, `and`, `bic`, `fadd`, `fsub`, `fmul`, `fdiv`, `ldr q`, `str q`, `dup`), strictly preserving `x18` and `v8..v15`.

### 2.6 `source/subsystems/interpreter/psi_wire.omg`
- Register canonical `encoding.md` op tags: `P_OP_FLOAT_CONST = 44`, `P_OP_FLOAT_FMA = 45`, `P_OP_FLOAT_CMP = 65`, `P_OP_FLOAT_POLICY = 99`, `P_OP_SCALAR_REPR_VIEW = 101`, `P_OP_SIMD_BIN = 142`, `P_OP_SIMD_UN = 143`, plus extensions `148..=152`.
- Pure bit-level IEEE 754 `f32`/`f64` and lane-wise 128-bit SIMD execution in `run_psi_module` (using `vec_hi: [u64; 256]` for upper 64 bits of SIMD values).

---

## 3. Positive / Negative Twin Test Plan (`source/application/omega/m15_test.omg`, Layer 8 — 10 Groups)
1. **G1:** Float lexing, exact decimal-to-IEEE-754 parsing, `0..10` range disambiguation, malformed literal & suffix mismatch refusals.
2. **G2:** Scalar `f32`/`f64` arithmetic, unfused vs explicit `fma`, `.psi` wire round-trip & execution agreement, mixed-type refusal.
3. **G3:** IEEE 754 comparisons (`-0.0 == +0.0`, NaN unordered laws) & Pass 3 refusal to fold `!(x < y) => x >= y`.
4. **G4:** Float domains & policies (`Finite`, `Trapping` with `crashes Trap`, `Saturating`), `Wrapping` / `+%` refusal, `NaN as +Finite` refusal, `Finite` div-by-zero refusal.
5. **G5:** Float conversions (`f32<->f64`, `int<->float`, `to_bits`/`from_bits`) & unqualified out-of-range / non-finite `float -> int` refusals.
6. **G6:** SIMD type formation & lane-wise integer ops (`i16x8`, `u8x16`, `i32x4`) + shape/shift/oversize refusals.
7. **G7:** SIMD two-input `shuffle`, `splat`, `extract`/`insert`, packed `f32x4`/`f64x2` ops + OOB lane/shuffle index refusals.
8. **G8:** SIMD memory load/store, edge-safe 4B/8B access, 16-byte aligned gate + unaligned/OOB/immutable-store refusals.
9. **G9:** x86-64 SSE2 native emission & PE64 verification + unchecked IR refusal.
10. **G10:** AArch64 NEON native emission, exact 32-bit LE instruction verification, `x18`/`v8..v15` preservation + unchecked IR refusal.

---

## 4. Stack-Size (1 MiB) & ~30 ms Native Test Bar Mitigation
- Add **0 bytes** of new arrays to `FlatIR` and **0 bytes** to `CfgStates`.
- Add **<= 512 bytes** (`val_flt_flags: [u8; 512]`, reset via `dirty_vals`) to `CheckState`.
- Allocate `PsiModule`/`PsiBuffer`/`PsiExecState`/`Pe64Image` only inside leaf test group machines in `m15_test.omg`.
