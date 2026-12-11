# M15 Engineering Blueprint — IEEE 754 Floating-Point (`f32`/`f64`) & Fixed-Width SIMD

## 1. Exact Specification Requirements

### 1.1 IEEE 754 Floating-Point (`wiki/spec/language/numeric_values.md`)
- **Fixed formats** (`f32` = IEEE binary32, `f64` = IEEE binary64, independent of host hardware):
  - `f32`: radix 2, precision 24 (23 fraction + implicit 1), 8-bit exponent (`-126..=127` normal, `-149` min subnormal), 4 bytes, align 4, `COPY_COPY`, `TYF_NO_PADDING | TYF_ALL_BITS_VALID`.
    - Canonical constants: `min = 0xFF7F_FFFF`, `max = 0x7F7F_FFFF`, `+inf = 0x7F80_0000`, `-inf = 0xFF80_0000`, `quiet_nan = 0x7FC0_0000`, `+0.0 = 0x0000_0000`, `-0.0 = 0x8000_0000`, `epsilon = 0x3400_0000`.
  - `f64`: radix 2, precision 53 (52 fraction + implicit 1), 11-bit exponent (`-1022..=1023` normal, `-1074` min subnormal), 8 bytes, align 8, `COPY_COPY`, `TYF_NO_PADDING | TYF_ALL_BITS_VALID`.
    - Canonical constants: `min = 0xFFEF_FFFF_FFFF_FFFF`, `max = 0x7FEF_FFFF_FFFF_FFFF`, `+inf = 0x7FF0_0000_0000_0000`, `-inf = 0xFFF0_0000_0000_0000`, `quiet_nan = 0x7FF8_0000_0000_0000`, `+0.0 = 0x0`, `-0.0 = 0x8000_0000_0000_0000`.
- **Literals & landing**:
  - Accept decimal (`3.14`, `0.5`, `1_000.25`) and scientific (`1e-5`, `1.5e+2`) literals with an optional `f32`/`f64` suffix (`3.14f32`, `2.5f64`, `1e3f64`).
  - Unsuffixed decimal literals round **once** (round-to-nearest, ties to even) to their target `f32` or `f64`. Suffixed literals keep their format and reject mismatched targets. `f32` and `f64` **never** convert implicitly to each other or to integers.
- **Rounding, contraction & control state**:
  - Default mode uses round-to-nearest ties-to-even, gradual underflow (no FTZ/DAZ), and masked hardware exceptions.
  - **No implicit FMA contraction**: never fuse `round(round(first * second) + third)` into `round(first * second + third)`. Explicit FMA uses its own op (`NearestIeeeFloatFusedMultiplyAdd`).
- **IEEE comparisons**:
  - Ordered comparisons (`<`, `<=`, `>`, `>=`) and `==` return `false` if either operand is NaN; `!=` returns `true` on NaN.
  - `-0.0 == +0.0` is `true`.
  - **Soundness rule**: never fold integer order complements (`!(left < right) => left >= right`) or unconditional `value == value => true` on floats.
- **Value qualifications & policies**:
  - `Finite` excludes NaN and `±Inf`; finite float ranges imply `Finite`.
  - `Unqualified`: quiet IEEE semantics (allows NaN/Inf).
  - `Trapping`: traps (`CRASH_TRAP`) if the result is NaN or `±Inf` (including propagated operands); requires a `crashes Trap` ceiling.
  - `Saturating`: clamps finite overflow to `±MAX_FINITE`; does **not** mask invalid ops (`0/0`, `Inf - Inf`) or division by `±0.0`.
  - `Wrapping` and suffixed policy operators (`+%`, `+|`, `+!`, etc.) are **forbidden** on floats.
- **Conversions**:
  - `f32 <-> f64`: total (`f32 -> f64` exact, `f64 -> f32` round-to-nearest-even; preserves `±0.0`, `±Inf`, NaN).
  - `int -> f32/f64`: total, round-to-nearest-even.
  - `f32/f64 -> int`: truncates toward zero.
    - Unqualified: requires a **proven `Finite`** input whose truncated value fits the target integer range (fails closed otherwise).
    - `Trapping`: traps on NaN, Inf, or out-of-range values.
    - `Saturating`: clamps to `[dst_min, dst_max]` and maps NaN to `0`.
    - `Wrapping`: forbidden.
  - Bit views (`|float|::to_bits`, `|float|::from_bits`): copy bits verbatim without quieting sNaN or altering payloads (`ScalarRepresentationView`).

### 1.2 Fixed-Width SIMD (`wiki/spec/language/simd.md` + `encoding.md` tags 142–143)
- **Type model**: static type `Simd<Element, LANE_COUNT>` fixes lane count `LANE_COUNT` and scalar lane type `Element` up to 128 bits (`u8x16`/`i8x16`, `u16x8`/`i16x8`, `u32x4`/`i32x4`, `u64x2`/`i64x2`, `f32x4`, `f64x2`). Lane 0 is the first element in memory; Psi and native execution must match per lane.
- **Packed integer ops** (`simd.md` + `encoding.md` tags 142/143):
  - Wrapping add/sub at lane width (`u8x16`, `i16x8`, `i32x4`, `u32x4`).
  - `min_i16x8` (signed 16-bit lane minimum), `gt_mask_i16x8` (`-1` if `left > right` else `0`), 128-bit `bit_and` and `bit_andnot` (`(!left) & right`), `abs_wrap_i16x8` (`-32768` wraps to `-32768`).
  - Arithmetic right shift by constant `count < elem_bits` (`0..=15` for `i16x8`).
  - Fixed two-input shuffle with constant lane indices in `0..2 * LANE_COUNT` (`0..7` left, `8..15` right for 8-lane vectors).
  - Widening `u8 -> i16` (4 or 8 bytes), saturating narrowing `i16 -> u8` (`<0 -> 0`, `>255 -> 255`), splat / constant vector, and horizontal `reduce_add`.
- **Packed float ops**: `f32x4` and `f64x2` lane-wise `+`, `-`, `*`, `/`, splat, shuffle, extract/insert.
- **Memory & alignment**:
  - Loads require a shared borrow covering the declared byte extent; stores require a `@mutable` borrow covering the same extent.
  - 4-byte and 8-byte loads/stores access only their declared bytes without overreading 16 bytes.
  - **Aligned** loads and stores require proven 16-byte alignment (`CHK_SIMD_ALIGN`); unaligned loads/stores and lane ops need no alignment proof.

---

## 2. File-by-File Compiler Architecture (New `source/` Layout)

### 2.1 `source/subsystems/source/lexer.omg`
- Add `public const TOK_FLOAT: u16 = 5;` right after `TOK_TICK_IDENT = 4`.
- Add float suffix constants: `FLT_SUF_NONE = 0`, `FLT_SUF_F32 = 1`, `FLT_SUF_F64 = 2`.
- Add `public data ParsedFloat [copy] { bits: u64; is_f64: u8; suf_kind: u8; ok: bool; }`.
- In `check_int`:
  - **Disambiguation**: enter `check_float` on `.` (`46`) only when `idx + 1 < src.length && is_digit(src[idx + 1])`, leaving `..` ranges (`0..10`) and non-decimal `.0` fields untouched. Also enter `check_float` on `e`/`E` (`101`/`69`) outside `0x`/`0b`/`0o` radices (optional `+`/`-` plus >= 1 digit).
  - Check the optional `f32`/`f64` suffix and emit `TOK_FLOAT`. Fail closed (`ok = false`) on bad exponents (`1e`, `1e+`) or multiple dots (`1.2.3`).
- Add `public machine parse_float_span(src: @[u8], start: u64, len: u64, want_f64: bool) -> ParsedFloat`:
  - Pure-integer decimal-to-IEEE-754 converter (`u64` mantissa up to 19 digits, base-10 `i32` exponent, bounded power-of-10 scaling with guard/round/sticky bits for exact ties-to-even rounding). Avoiding host floats keeps self-hosting bit-identical across hosts.

### 2.2 `source/subsystems/compiler/foundation/program.omg`
- `TY_F32 = 25` and `TY_F64 = 26` already exist in `seed_builtin_types` (`bit_width: 32/64, byte_size: 4/8, align: 4/8, COPY_COPY, TYF_NO_PADDING | TYF_ALL_BITS_VALID`).
- Add `public const TYK_SIMD: u8 = 11;`, interned in `prog.types[27..=255]` (`elem_ty = lane scalar TypeId`, `array_len = lane count N`, `bit_width = elem_bits * N`, `byte_size = elem_bytes * N`, `align = byte_size` capped at 16, `copy_kind = COPY_COPY`, `layout_flags = TYF_NO_PADDING | TYF_ALL_BITS_VALID`).
- Add 9 `CHK_*` diagnostic codes (after `CHK_WIRE_DECODE_TOTALITY = 76` and `cli.omg` `77..79` — use `80..=88`, verifying against `cli.omg`):
  - `CHK_FLOAT_WRAP_FORBIDDEN`
  - `CHK_FLOAT_NOT_FINITE`
  - `CHK_FLOAT_INT_RANGE`
  - `CHK_FLOAT_DIV_ZERO`
  - `CHK_FLOAT_TYPE_MISMATCH`
  - `CHK_SIMD_LANE_OOB`
  - `CHK_SIMD_SHAPE_MISMATCH`
  - `CHK_SIMD_ALIGN`
  - `CHK_SIMD_ACCESS_BOUNDS`
- **`Finite` domain note**: keep `DOM_FIRST_USER_BIT = 4` unchanged so M9 tests stay green; track `Finite` as a built-in float domain via `prog.finite_domain_bit: u8` (1 byte, zero loop changes).

### 2.3 `source/subsystems/compiler/foundation/flat_ir.omg`
- Add `public const TY_SIMD_BASE: u16 = 4000;` (`4000 + prog.types[] TypeId`, matching `TY_LAYOUT_BASE = 3000`).
- Add helpers: `is_float_type(ty: u16) -> bool`, `is_simd_type(ty: u16) -> bool`, `simd_tid(ty: u16) -> u64`.
- Add 17 `OP_*` opcodes after `OP_ALIGN_OF_LOC = 87` (**zero new arrays in `FlatIR`**):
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
- **Pass 1 / 1.5:** Parse `Simd<T, N>` and shorthands (`i16x8`, `u8x16`, `i32x4`, `f32x4`, `f64x2`), check scalar `T`, power-of-two `N` (`2,4,8,16`), and `N * sizeof(T) <= 16`, then intern `TYK_SIMD` in `prog.types[]`. Reject `f32 in Wrapping` and `f64 in Wrapping`.
- **Pass 2:** Lower `TOK_FLOAT`, float `+ - * /` and unary `-`, float comparisons (`OP_FCMP`), `as` casts, float helpers (`|float|::to_bits`, `from_bits`, `is_nan`, `is_finite`, `fma`), and SIMD intrinsics (`Simd::splat`, `load`, `load_aligned`, `store`, `store_aligned`, `add_wrap`, `sub_wrap`, `min`, `gt_mask`, `and`, `andnot`, `shr_arith`, `abs_wrap`, `shuffle`, `widen_i16`, `narrow_sat_u8`, `extract`, `insert`, `reduce_add`, plus packed float `+ - * /`).
- **Pass 3:** Add **512 bytes** (`val_flt_flags: [u8; 512]`, reset via `dirty_vals`) to `CheckState` and 0 bytes to `CfgStates`. Enforce all float and SIMD rules fail-closed: forbid `Wrapping` on floats, require `CRASH_TRAP` for `Trapping`, reject `0.0` in `Finite` division, block complement folding on `OP_FCMP`, record `FLT_KNOWN_FINITE` on `is_finite(x)` branches, require proven `Finite` + in-range values for unqualified `float -> int`, and check SIMD shapes, shuffle/lane/shift bounds, byte extents, and 16-byte alignment.

### 2.5 `source/subsystems/compiler/psi-to-native/{emit,emit_arm64}.omg`
- **x86-64 SSE2 (`emit.omg`):** Emit `movss`/`movsd`, `addss`/`addsd`, `subss`/`subsd`, `mulss`/`mulsd`, `divss`/`divsd`, sign-bit XOR for `OP_FNEG`, NaN-safe `ucomiss`/`ucomisd`, `cvtsi2ss/sd`, `cvttss2si/sd`, `cvtss2sd`, `cvtsd2ss`, `movq`, `ud2` on `Trapping` NaN/Inf, and 128-bit `movdqu`/`movdqa`, `paddb`/`paddw`/`paddd`, `psubw`/`psubd`, `pminsw`, `pcmpgtw`, `pand`/`pandn`, `psraw`, `packuswb`, `punpcklbw`, `addps`/`subps`/`mulps`/`divps`, `addpd`/`subpd`/`mulpd`/`divpd`.
- **AArch64 NEON (`emit_arm64.omg`):** Emit scalar `fadd`/`fsub`/`fmul`/`fdiv`/`fneg`/`fcmp`/`scvtf`/`ucvtf`/`fcvtzs`/`fcvtzu`/`fcvt`/`fmov`, and NEON `.4s`/`.2d`/`.8h`/`.16b` (`add`, `sub`, `smin`, `cmgt`, `and`, `bic`, `fadd`, `fsub`, `fmul`, `fdiv`, `ldr q`, `str q`, `dup`), leaving `x18` and `v8..v15` untouched.

### 2.6 `source/subsystems/interpreter/psi_wire.omg`
- Register `encoding.md` op tags `P_OP_FLOAT_CONST = 44`, `P_OP_FLOAT_FMA = 45`, `P_OP_FLOAT_CMP = 65`, `P_OP_FLOAT_POLICY = 99`, `P_OP_SCALAR_REPR_VIEW = 101`, `P_OP_SIMD_BIN = 142`, `P_OP_SIMD_UN = 143`, and extensions `148..=152`.
- Implement bit-level IEEE 754 `f32`/`f64` and lane-wise 128-bit SIMD execution in `run_psi_module`, storing the upper 64 bits of SIMD values in `vec_hi: [u64; 256]`.

---

## 3. Positive / Negative Twin Test Plan (`source/application/omega/m15_test.omg`, Layer 8 — 10 Groups)
1. **G1:** Float lexing, exact decimal-to-IEEE-754 parsing, `0..10` range disambiguation, and malformed literal / suffix mismatch refusals.
2. **G2:** Scalar `f32`/`f64` arithmetic, unfused vs explicit `fma`, `.psi` wire round-trip and execution agreement, and mixed-type refusal.
3. **G3:** IEEE 754 comparisons (`-0.0 == +0.0`, NaN unordered rules) and Pass 3 refusing to fold `!(x < y) => x >= y`.
4. **G4:** Float domains and policies (`Finite`, `Trapping` with `crashes Trap`, `Saturating`), plus `Wrapping` / `+%`, `NaN as +Finite`, and `Finite` div-by-zero refusals.
5. **G5:** Float conversions (`f32<->f64`, `int<->float`, `to_bits`/`from_bits`) and unqualified out-of-range / non-finite `float -> int` refusals.
6. **G6:** SIMD types and lane-wise integer ops (`i16x8`, `u8x16`, `i32x4`), plus shape/shift/oversize refusals.
7. **G7:** Two-input `shuffle`, `splat`, `extract`/`insert`, packed `f32x4`/`f64x2` ops, and OOB lane/shuffle index refusals.
8. **G8:** SIMD loads/stores, edge-safe 4B/8B access, 16-byte aligned check, and unaligned/OOB/immutable-store refusals.
9. **G9:** x86-64 SSE2 emission, PE64 checks, and unchecked-IR refusal.
10. **G10:** AArch64 NEON emission, exact 32-bit LE word checks, `x18`/`v8..v15` preservation, and unchecked-IR refusal.

---

## 4. Stack-Size (1 MiB) & ~30 ms Native Test Bar Mitigation
- Add **0 bytes** of new arrays to `FlatIR` and **0 bytes** to `CfgStates`.
- Add **<= 512 bytes** (`val_flt_flags: [u8; 512]`, reset via `dirty_vals`) to `CheckState`.
- Allocate `PsiModule`/`PsiBuffer`/`PsiExecState`/`Pe64Image` only inside leaf test machines in `m15_test.omg`.
