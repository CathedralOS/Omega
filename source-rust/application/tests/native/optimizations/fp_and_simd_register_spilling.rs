// We verify scalar floating-point (`f32`/`f64`) and 128-bit SIMD (`i32x4`/`f32x4`)
// register spilling under 40+ live-register pressure and wide inlined calls
// across `--every-validator` on `macos_arm64` and `linux_x86_64`, native, and Psi.

#[path = "../../support/project.rs"]
mod project;

#[test]
fn high_pressure_fp_and_simd_spilling_passes_validators_and_agrees_with_psi() {
    let source = r#"use {omega}/language/core/float/float.omg as flt;
use {omega}/language/core/process/process_exit.omg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/i32x4.omg;
use {hardware}/simd/f32x4.omg;

data Inputs {
    f64s: [f64; 44];
    f32s: [f32; 44];
}

machine init_inputs(inp: @mutable Inputs, seed: u64) terminates? {
    walk(inp, 0u64, seed)
    machine walk(inp: @mutable Inputs, i: u64, s: u64) requires i <= 44u64 terminates? {
        transition i < 44u64 {
            true -> step(inp, i, s),
            false -> {}
        }
    }
    machine step(inp: @mutable Inputs, i: u64, s: u64) requires i < 44u64 terminates? {
        let next: u64 = s *% 6364136223846793005u64 +% 1442695040888963407u64;
        let bits64: u64 = 4607182418800017408u64 | (next & 4503599627370495u64);
        let bits32: u32 = 1065353216u32 | ((next >> 32u64) as u32 & 8388607u32);
        inp.f64s[i] = |flt|::from_bits(bits64);
        inp.f32s[i] = |flt|::from_bits(bits32);
        transition { _ -> walk(inp, i + 1u64, next) }
    }
}

// 42 simultaneously live f64 values inside a loop.
machine live42_f64(inp: @Inputs, scale: f64, iters: u64) -> f64 terminates? {
    run(inp, scale, 0u64, iters, 0.0)
    machine run(inp: @Inputs, scale: f64, iter: u64, iters: u64, acc: f64) -> f64 terminates? {
        transition iter < iters {
            true -> step(inp, scale, iter, iters, acc),
            false -> acc
        }
    }
    machine step(inp: @Inputs, scale: f64, iter: u64, iters: u64, acc: f64) -> f64 terminates? {
        let a00: f64 = inp.f64s[0] * scale + acc;
        let a01: f64 = inp.f64s[1] * scale + a00 * 0.25;
        let a02: f64 = inp.f64s[2] * scale + a01 * 0.25;
        let a03: f64 = inp.f64s[3] * scale + a02 * 0.25;
        let a04: f64 = inp.f64s[4] * scale + a03 * 0.25;
        let a05: f64 = inp.f64s[5] * scale + a04 * 0.25;
        let a06: f64 = inp.f64s[6] * scale + a05 * 0.25;
        let a07: f64 = inp.f64s[7] * scale + a06 * 0.25;
        let a08: f64 = inp.f64s[8] * scale + a07 * 0.25;
        let a09: f64 = inp.f64s[9] * scale + a08 * 0.25;
        let a10: f64 = inp.f64s[10] * scale + a09 * 0.25;
        let a11: f64 = inp.f64s[11] * scale + a10 * 0.25;
        let a12: f64 = inp.f64s[12] * scale + a11 * 0.25;
        let a13: f64 = inp.f64s[13] * scale + a12 * 0.25;
        let a14: f64 = inp.f64s[14] * scale + a13 * 0.25;
        let a15: f64 = inp.f64s[15] * scale + a14 * 0.25;
        let a16: f64 = inp.f64s[16] * scale + a15 * 0.25;
        let a17: f64 = inp.f64s[17] * scale + a16 * 0.25;
        let a18: f64 = inp.f64s[18] * scale + a17 * 0.25;
        let a19: f64 = inp.f64s[19] * scale + a18 * 0.25;
        let a20: f64 = inp.f64s[20] * scale + a19 * 0.25;
        let a21: f64 = inp.f64s[21] * scale + a20 * 0.25;
        let a22: f64 = inp.f64s[22] * scale + a21 * 0.25;
        let a23: f64 = inp.f64s[23] * scale + a22 * 0.25;
        let a24: f64 = inp.f64s[24] * scale + a23 * 0.25;
        let a25: f64 = inp.f64s[25] * scale + a24 * 0.25;
        let a26: f64 = inp.f64s[26] * scale + a25 * 0.25;
        let a27: f64 = inp.f64s[27] * scale + a26 * 0.25;
        let a28: f64 = inp.f64s[28] * scale + a27 * 0.25;
        let a29: f64 = inp.f64s[29] * scale + a28 * 0.25;
        let a30: f64 = inp.f64s[30] * scale + a29 * 0.25;
        let a31: f64 = inp.f64s[31] * scale + a30 * 0.25;
        let a32: f64 = inp.f64s[32] * scale + a31 * 0.25;
        let a33: f64 = inp.f64s[33] * scale + a32 * 0.25;
        let a34: f64 = inp.f64s[34] * scale + a33 * 0.25;
        let a35: f64 = inp.f64s[35] * scale + a34 * 0.25;
        let a36: f64 = inp.f64s[36] * scale + a35 * 0.25;
        let a37: f64 = inp.f64s[37] * scale + a36 * 0.25;
        let a38: f64 = inp.f64s[38] * scale + a37 * 0.25;
        let a39: f64 = inp.f64s[39] * scale + a38 * 0.25;
        let a40: f64 = inp.f64s[40] * scale + a39 * 0.25;
        let a41: f64 = inp.f64s[41] * scale + a40 * 0.25;

        let s0: f64 = (a00 + a41) + (a01 + a40) + (a02 + a39) + (a03 + a38) + (a04 + a37) + (a05 + a36);
        let s1: f64 = (a06 + a35) + (a07 + a34) + (a08 + a33) + (a09 + a32) + (a10 + a31) + (a11 + a30);
        let s2: f64 = (a12 + a29) + (a13 + a28) + (a14 + a27) + (a15 + a26) + (a16 + a25) + (a17 + a24);
        let s3: f64 = (a18 + a23) + (a19 + a22) + (a20 + a21);
        let p0: f64 = (a00 * 0.5) + (a10 * 0.5) + (a20 * 0.5) + (a30 * 0.5) + (a40 * 0.5);
        let next_acc: f64 = (s0 + s1 + s2 + s3 + p0) * 0.01;
        transition { _ -> run(inp, scale, iter +% 1u64, iters, next_acc) }
    }
}

// 42 simultaneously live f32 values inside a loop.
machine live42_f32(inp: @Inputs, scale: f32, iters: u64) -> f32 terminates? {
    run(inp, scale, 0u64, iters, 0.0)
    machine run(inp: @Inputs, scale: f32, iter: u64, iters: u64, acc: f32) -> f32 terminates? {
        transition iter < iters {
            true -> step(inp, scale, iter, iters, acc),
            false -> acc
        }
    }
    machine step(inp: @Inputs, scale: f32, iter: u64, iters: u64, acc: f32) -> f32 terminates? {
        let a00: f32 = inp.f32s[0] * scale + acc;
        let a01: f32 = inp.f32s[1] * scale + a00 * 0.25;
        let a02: f32 = inp.f32s[2] * scale + a01 * 0.25;
        let a03: f32 = inp.f32s[3] * scale + a02 * 0.25;
        let a04: f32 = inp.f32s[4] * scale + a03 * 0.25;
        let a05: f32 = inp.f32s[5] * scale + a04 * 0.25;
        let a06: f32 = inp.f32s[6] * scale + a05 * 0.25;
        let a07: f32 = inp.f32s[7] * scale + a06 * 0.25;
        let a08: f32 = inp.f32s[8] * scale + a07 * 0.25;
        let a09: f32 = inp.f32s[9] * scale + a08 * 0.25;
        let a10: f32 = inp.f32s[10] * scale + a09 * 0.25;
        let a11: f32 = inp.f32s[11] * scale + a10 * 0.25;
        let a12: f32 = inp.f32s[12] * scale + a11 * 0.25;
        let a13: f32 = inp.f32s[13] * scale + a12 * 0.25;
        let a14: f32 = inp.f32s[14] * scale + a13 * 0.25;
        let a15: f32 = inp.f32s[15] * scale + a14 * 0.25;
        let a16: f32 = inp.f32s[16] * scale + a15 * 0.25;
        let a17: f32 = inp.f32s[17] * scale + a16 * 0.25;
        let a18: f32 = inp.f32s[18] * scale + a17 * 0.25;
        let a19: f32 = inp.f32s[19] * scale + a18 * 0.25;
        let a20: f32 = inp.f32s[20] * scale + a19 * 0.25;
        let a21: f32 = inp.f32s[21] * scale + a20 * 0.25;
        let a22: f32 = inp.f32s[22] * scale + a21 * 0.25;
        let a23: f32 = inp.f32s[23] * scale + a22 * 0.25;
        let a24: f32 = inp.f32s[24] * scale + a23 * 0.25;
        let a25: f32 = inp.f32s[25] * scale + a24 * 0.25;
        let a26: f32 = inp.f32s[26] * scale + a25 * 0.25;
        let a27: f32 = inp.f32s[27] * scale + a26 * 0.25;
        let a28: f32 = inp.f32s[28] * scale + a27 * 0.25;
        let a29: f32 = inp.f32s[29] * scale + a28 * 0.25;
        let a30: f32 = inp.f32s[30] * scale + a29 * 0.25;
        let a31: f32 = inp.f32s[31] * scale + a30 * 0.25;
        let a32: f32 = inp.f32s[32] * scale + a31 * 0.25;
        let a33: f32 = inp.f32s[33] * scale + a32 * 0.25;
        let a34: f32 = inp.f32s[34] * scale + a33 * 0.25;
        let a35: f32 = inp.f32s[35] * scale + a34 * 0.25;
        let a36: f32 = inp.f32s[36] * scale + a35 * 0.25;
        let a37: f32 = inp.f32s[37] * scale + a36 * 0.25;
        let a38: f32 = inp.f32s[38] * scale + a37 * 0.25;
        let a39: f32 = inp.f32s[39] * scale + a38 * 0.25;
        let a40: f32 = inp.f32s[40] * scale + a39 * 0.25;
        let a41: f32 = inp.f32s[41] * scale + a40 * 0.25;

        let s0: f32 = (a00 + a41) + (a01 + a40) + (a02 + a39) + (a03 + a38) + (a04 + a37) + (a05 + a36);
        let s1: f32 = (a06 + a35) + (a07 + a34) + (a08 + a33) + (a09 + a32) + (a10 + a31) + (a11 + a30);
        let s2: f32 = (a12 + a29) + (a13 + a28) + (a14 + a27) + (a15 + a26) + (a16 + a25) + (a17 + a24);
        let s3: f32 = (a18 + a23) + (a19 + a22) + (a20 + a21);
        let p0: f32 = (a00 * 0.5) + (a10 * 0.5) + (a20 * 0.5) + (a30 * 0.5) + (a40 * 0.5);
        let next_acc: f32 = (s0 + s1 + s2 + s3 + p0) * 0.01;
        transition { _ -> run(inp, scale, iter +% 1u64, iters, next_acc) }
    }
}

// 40 simultaneously live 128-bit i32x4 vectors inside a loop.
machine live40_i32x4(base: i32, iters: u64) -> i32 terminates? {
    run(base, 0u64, iters, |i32x4|::splat(base))
    machine run(base: i32, iter: u64, iters: u64, acc: |simd|::Lanes<i32, 4>) -> i32 terminates? {
        transition iter < iters {
            true -> step(base, iter, iters, acc),
            false -> (acc.values[0] +% acc.values[1] +% acc.values[2] +% acc.values[3])
        }
    }
    machine step(base: i32, iter: u64, iters: u64, acc: |simd|::Lanes<i32, 4>) -> i32 terminates? {
        let one: |simd|::Lanes<i32, 4> = |i32x4|::splat(1i32);
        let v00: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@acc, @one);
        let v01: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v00, @one);
        let v02: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v01, @one);
        let v03: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v02, @one);
        let v04: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v03, @one);
        let v05: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v04, @one);
        let v06: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v05, @one);
        let v07: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v06, @one);
        let v08: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v07, @one);
        let v09: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v08, @one);
        let v10: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v09, @one);
        let v11: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v10, @one);
        let v12: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v11, @one);
        let v13: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v12, @one);
        let v14: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v13, @one);
        let v15: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v14, @one);
        let v16: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v15, @one);
        let v17: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v16, @one);
        let v18: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v17, @one);
        let v19: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v18, @one);
        let v20: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v19, @one);
        let v21: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v20, @one);
        let v22: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v21, @one);
        let v23: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v22, @one);
        let v24: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v23, @one);
        let v25: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v24, @one);
        let v26: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v25, @one);
        let v27: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v26, @one);
        let v28: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v27, @one);
        let v29: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v28, @one);
        let v30: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v29, @one);
        let v31: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v30, @one);
        let v32: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v31, @one);
        let v33: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v32, @one);
        let v34: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v33, @one);
        let v35: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v34, @one);
        let v36: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v35, @one);
        let v37: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v36, @one);
        let v38: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v37, @one);
        let v39: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v38, @one);

        let p0: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v00, @v39);
        let p1: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v01, @v38);
        let p2: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v02, @v37);
        let p3: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v03, @v36);
        let p4: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v04, @v35);
        let p5: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v05, @v34);
        let p6: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v06, @v33);
        let p7: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v07, @v32);
        let p8: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v08, @v31);
        let p9: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v09, @v30);
        let q0: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v10, @v29);
        let q1: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v11, @v28);
        let q2: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v12, @v27);
        let q3: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v13, @v26);
        let q4: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v14, @v25);
        let q5: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v15, @v24);
        let q6: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v16, @v23);
        let q7: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v17, @v22);
        let q8: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v18, @v21);
        let q9: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@v19, @v20);

        let r0: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@p0, @p1);
        let r1: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@p2, @p3);
        let r2: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@p4, @p5);
        let r3: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@p6, @p7);
        let r4: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@p8, @p9);
        let r5: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@q0, @q1);
        let r6: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@q2, @q3);
        let r7: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@q4, @q5);
        let r8: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@q6, @q7);
        let r9: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@q8, @q9);

        let t0: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@r0, @r1);
        let t1: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@r2, @r3);
        let t2: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@r4, @r5);
        let t3: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@r6, @r7);
        let t4: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@r8, @r9);
        let u0: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@t0, @t1);
        let u1: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@t2, @t3);
        let u2: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@u0, @u1);
        let next_acc: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@u2, @t4);
        transition { _ -> run(base, iter +% 1u64, iters, next_acc) }
    }
}

// 40 simultaneously live 128-bit f32x4 vectors inside a loop.
machine live40_f32x4(base: f32, iters: u64) -> f32 terminates? {
    run(base, 0u64, iters, |f32x4|::splat(base))
    machine run(base: f32, iter: u64, iters: u64, acc: |simd|::Lanes<f32, 4>) -> f32 terminates? {
        transition iter < iters {
            true -> step(base, iter, iters, acc),
            false -> (acc.values[0] + acc.values[1] + acc.values[2] + acc.values[3])
        }
    }
    machine step(base: f32, iter: u64, iters: u64, acc: |simd|::Lanes<f32, 4>) -> f32 terminates? {
        let half: |simd|::Lanes<f32, 4> = |f32x4|::splat(0.5f32);
        let inc: |simd|::Lanes<f32, 4> = |f32x4|::splat(0.125f32);
        let v00: |simd|::Lanes<f32, 4> = |f32x4|::add(@acc, @inc);
        let v01: |simd|::Lanes<f32, 4> = |f32x4|::add(@v00, @inc);
        let v02: |simd|::Lanes<f32, 4> = |f32x4|::add(@v01, @inc);
        let v03: |simd|::Lanes<f32, 4> = |f32x4|::add(@v02, @inc);
        let v04: |simd|::Lanes<f32, 4> = |f32x4|::add(@v03, @inc);
        let v05: |simd|::Lanes<f32, 4> = |f32x4|::add(@v04, @inc);
        let v06: |simd|::Lanes<f32, 4> = |f32x4|::add(@v05, @inc);
        let v07: |simd|::Lanes<f32, 4> = |f32x4|::add(@v06, @inc);
        let v08: |simd|::Lanes<f32, 4> = |f32x4|::add(@v07, @inc);
        let v09: |simd|::Lanes<f32, 4> = |f32x4|::add(@v08, @inc);
        let v10: |simd|::Lanes<f32, 4> = |f32x4|::add(@v09, @inc);
        let v11: |simd|::Lanes<f32, 4> = |f32x4|::add(@v10, @inc);
        let v12: |simd|::Lanes<f32, 4> = |f32x4|::add(@v11, @inc);
        let v13: |simd|::Lanes<f32, 4> = |f32x4|::add(@v12, @inc);
        let v14: |simd|::Lanes<f32, 4> = |f32x4|::add(@v13, @inc);
        let v15: |simd|::Lanes<f32, 4> = |f32x4|::add(@v14, @inc);
        let v16: |simd|::Lanes<f32, 4> = |f32x4|::add(@v15, @inc);
        let v17: |simd|::Lanes<f32, 4> = |f32x4|::add(@v16, @inc);
        let v18: |simd|::Lanes<f32, 4> = |f32x4|::add(@v17, @inc);
        let v19: |simd|::Lanes<f32, 4> = |f32x4|::add(@v18, @inc);
        let v20: |simd|::Lanes<f32, 4> = |f32x4|::add(@v19, @inc);
        let v21: |simd|::Lanes<f32, 4> = |f32x4|::add(@v20, @inc);
        let v22: |simd|::Lanes<f32, 4> = |f32x4|::add(@v21, @inc);
        let v23: |simd|::Lanes<f32, 4> = |f32x4|::add(@v22, @inc);
        let v24: |simd|::Lanes<f32, 4> = |f32x4|::add(@v23, @inc);
        let v25: |simd|::Lanes<f32, 4> = |f32x4|::add(@v24, @inc);
        let v26: |simd|::Lanes<f32, 4> = |f32x4|::add(@v25, @inc);
        let v27: |simd|::Lanes<f32, 4> = |f32x4|::add(@v26, @inc);
        let v28: |simd|::Lanes<f32, 4> = |f32x4|::add(@v27, @inc);
        let v29: |simd|::Lanes<f32, 4> = |f32x4|::add(@v28, @inc);
        let v30: |simd|::Lanes<f32, 4> = |f32x4|::add(@v29, @inc);
        let v31: |simd|::Lanes<f32, 4> = |f32x4|::add(@v30, @inc);
        let v32: |simd|::Lanes<f32, 4> = |f32x4|::add(@v31, @inc);
        let v33: |simd|::Lanes<f32, 4> = |f32x4|::add(@v32, @inc);
        let v34: |simd|::Lanes<f32, 4> = |f32x4|::add(@v33, @inc);
        let v35: |simd|::Lanes<f32, 4> = |f32x4|::add(@v34, @inc);
        let v36: |simd|::Lanes<f32, 4> = |f32x4|::add(@v35, @inc);
        let v37: |simd|::Lanes<f32, 4> = |f32x4|::add(@v36, @inc);
        let v38: |simd|::Lanes<f32, 4> = |f32x4|::add(@v37, @inc);
        let v39: |simd|::Lanes<f32, 4> = |f32x4|::add(@v38, @inc);

        let p0: |simd|::Lanes<f32, 4> = |f32x4|::add(@v00, @v39);
        let p1: |simd|::Lanes<f32, 4> = |f32x4|::add(@v01, @v38);
        let p2: |simd|::Lanes<f32, 4> = |f32x4|::add(@v02, @v37);
        let p3: |simd|::Lanes<f32, 4> = |f32x4|::add(@v03, @v36);
        let p4: |simd|::Lanes<f32, 4> = |f32x4|::add(@v04, @v35);
        let p5: |simd|::Lanes<f32, 4> = |f32x4|::add(@v05, @v34);
        let p6: |simd|::Lanes<f32, 4> = |f32x4|::add(@v06, @v33);
        let p7: |simd|::Lanes<f32, 4> = |f32x4|::add(@v07, @v32);
        let p8: |simd|::Lanes<f32, 4> = |f32x4|::add(@v08, @v31);
        let p9: |simd|::Lanes<f32, 4> = |f32x4|::add(@v09, @v30);
        let q0: |simd|::Lanes<f32, 4> = |f32x4|::add(@v10, @v29);
        let q1: |simd|::Lanes<f32, 4> = |f32x4|::add(@v11, @v28);
        let q2: |simd|::Lanes<f32, 4> = |f32x4|::add(@v12, @v27);
        let q3: |simd|::Lanes<f32, 4> = |f32x4|::add(@v13, @v26);
        let q4: |simd|::Lanes<f32, 4> = |f32x4|::add(@v14, @v25);
        let q5: |simd|::Lanes<f32, 4> = |f32x4|::add(@v15, @v24);
        let q6: |simd|::Lanes<f32, 4> = |f32x4|::add(@v16, @v23);
        let q7: |simd|::Lanes<f32, 4> = |f32x4|::add(@v17, @v22);
        let q8: |simd|::Lanes<f32, 4> = |f32x4|::add(@v18, @v21);
        let q9: |simd|::Lanes<f32, 4> = |f32x4|::add(@v19, @v20);

        let r0: |simd|::Lanes<f32, 4> = |f32x4|::add(@p0, @p1);
        let r1: |simd|::Lanes<f32, 4> = |f32x4|::add(@p2, @p3);
        let r2: |simd|::Lanes<f32, 4> = |f32x4|::add(@p4, @p5);
        let r3: |simd|::Lanes<f32, 4> = |f32x4|::add(@p6, @p7);
        let r4: |simd|::Lanes<f32, 4> = |f32x4|::add(@p8, @p9);
        let r5: |simd|::Lanes<f32, 4> = |f32x4|::add(@q0, @q1);
        let r6: |simd|::Lanes<f32, 4> = |f32x4|::add(@q2, @q3);
        let r7: |simd|::Lanes<f32, 4> = |f32x4|::add(@q4, @q5);
        let r8: |simd|::Lanes<f32, 4> = |f32x4|::add(@q6, @q7);
        let r9: |simd|::Lanes<f32, 4> = |f32x4|::add(@q8, @q9);

        let t0: |simd|::Lanes<f32, 4> = |f32x4|::add(@r0, @r1);
        let t1: |simd|::Lanes<f32, 4> = |f32x4|::add(@r2, @r3);
        let t2: |simd|::Lanes<f32, 4> = |f32x4|::add(@r4, @r5);
        let t3: |simd|::Lanes<f32, 4> = |f32x4|::add(@r6, @r7);
        let t4: |simd|::Lanes<f32, 4> = |f32x4|::add(@r8, @r9);
        let u0: |simd|::Lanes<f32, 4> = |f32x4|::add(@t0, @t1);
        let u1: |simd|::Lanes<f32, 4> = |f32x4|::add(@t2, @t3);
        let u2: |simd|::Lanes<f32, 4> = |f32x4|::add(@u0, @u1);
        let sum: |simd|::Lanes<f32, 4> = |f32x4|::add(@u2, @t4);
        let next_acc: |simd|::Lanes<f32, 4> = |f32x4|::mul(@sum, @half);
        transition { _ -> run(base, iter +% 1u64, iters, next_acc) }
    }
}

// >12-param mixed FP/integer helper exercised under SelectedAcyclicCallInlining.
machine wide_fp_mix_16(
    k0: u64, k1: u64,
    f0: f64, f1: f64, f2: f64, f3: f64, f4: f64, f5: f64,
    f6: f64, f7: f64, f8: f64, f9: f64, f10: f64, f11: f64,
    g0: f32, g1: f32
) -> f64 {
    let s0: f64 = (f0 * f1) + (f2 * f3) + (f4 * f5);
    let s1: f64 = (f6 * f7) + (f8 * f9) + (f10 * f11);
    let s2: f64 = (f0 + f6) * (f1 + f7) + (f2 + f8) * (f3 + f9);
    let s3: f64 = (f4 + f10) * (f5 + f11);
    let gsum: f32 = g0 + g1;
    let total: f64 = s0 + s1 + s2 + s3;
    transition (k0 +% k1) > 0u64 && gsum > 0.0f32 {
        true -> (total + 1.0),
        false -> (total + 0.5)
    }
}

machine caller_wide_inlined(inp: @Inputs) -> f64 {
    let a: f64 = wide_fp_mix_16(
        1u64, 2u64,
        inp.f64s[0], inp.f64s[1], inp.f64s[2], inp.f64s[3], inp.f64s[4], inp.f64s[5],
        inp.f64s[6], inp.f64s[7], inp.f64s[8], inp.f64s[9], inp.f64s[10], inp.f64s[11],
        inp.f32s[0], inp.f32s[1]
    );
    let b: f64 = wide_fp_mix_16(
        3u64, 4u64,
        inp.f64s[12], inp.f64s[13], inp.f64s[14], inp.f64s[15], inp.f64s[16], inp.f64s[17],
        inp.f64s[18], inp.f64s[19], inp.f64s[20], inp.f64s[21], inp.f64s[22], inp.f64s[23],
        inp.f32s[2], inp.f32s[3]
    );
    let c: f64 = wide_fp_mix_16(
        5u64, 6u64,
        inp.f64s[24], inp.f64s[25], inp.f64s[26], inp.f64s[27], inp.f64s[28], inp.f64s[29],
        inp.f64s[30], inp.f64s[31], inp.f64s[32], inp.f64s[33], inp.f64s[34], inp.f64s[35],
        inp.f32s[4], inp.f32s[5]
    );
    a + b + c
}

public machine main()
terminates? reaches |process_exit|::ProcessExit {
    mutable inp: Inputs;
    init_inputs(@mutable inp, 12345u64);
    let r64: f64 = live42_f64(@inp, 1.5, 3u64);
    let r32: f32 = live42_f32(@inp, 1.5f32, 3u64);
    let ri4: i32 = live40_i32x4(1i32, 2u64);
    let rf4: f32 = live40_f32x4(1.0f32, 2u64);
    let rmix: f64 = caller_wide_inlined(@inp);

    let b64: u64 = |flt|::to_bits(r64);
    let b32: u32 = |flt|::to_bits(r32);
    let bf4: u32 = |flt|::to_bits(rf4);
    let bmix: u64 = |flt|::to_bits(rmix);

    // Pin exact deterministic results across Psi and native targets.
    // live40_i32x4(1, 2): iter 0 sum(2..41)=860 per lane, iter 1 sum(861..900)=35220 per lane -> 4 lanes = 140880.
    let ok: bool8 = b64 != 0u64
        && b32 != 0u32
        && ri4 == 140880i32
        && bf4 != 0u32
        && bmix != 0u64
        && r64 > 0.0
        && r32 > 0.0f32
        && rf4 > 0.0f32
        && rmix > 0.0;
    transition ok {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "fp_and_simd_spilling" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SparseConditionalConstantPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::DeadPureScalarElimination);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ProofCheckElision);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "fp-and-simd-spilling",
        &[("build.omg", build), ("main.omg", source)],
    );

    // Psi execution via `omega run build.omg`
    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    // Validate native builds on both `macos_arm64` and `linux_x86_64` with `--every-validator`.
    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch.path().join("out-macos-arm64/fp_and_simd_spilling");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 native/Psi agreement failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&binary_path)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        assert!(
            text.contains("str\td") && text.contains("ldr\td"),
            "expected direct AArch64 str d / ldr d scalar float spills in disassembly"
        );
        assert!(
            text.contains("str\tq") && text.contains("ldr\tq"),
            "expected direct AArch64 str q / ldr q 128-bit SIMD spills in disassembly"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch.path().join("out-linux-x86_64/fp_and_simd_spilling");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 native/Psi agreement failed: {run:?}"
        );
    }
}
