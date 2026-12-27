// Vectorized 8-wide SIMD batch kernels for Stage 06 interval relaxation,
// interval comparison discharge, and overflow-free mathematical add/sub checks.
//
// Runtime dispatch selects AVX-512 -> AVX2 -> SSE2 on x86-64 and NEON on
// AArch64. Every kernel pads partial tails to full vector width so tail items
// run through the same vectorized instructions with zero unvectorized paths.

#[cfg(target_arch = "x86_64")]
use std::sync::OnceLock;

#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, PartialEq, Eq)]
enum X86ProverSimdTier {
    Avx512,
    Avx2,
    Sse2,
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn detect_x86_tier() -> X86ProverSimdTier {
    static TIER: OnceLock<X86ProverSimdTier> = OnceLock::new();
    *TIER.get_or_init(|| {
        if std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512bw")
            && std::is_x86_feature_detected!("avx512vl")
        {
            X86ProverSimdTier::Avx512
        } else if std::is_x86_feature_detected!("avx2") {
            X86ProverSimdTier::Avx2
        } else {
            X86ProverSimdTier::Sse2
        }
    })
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
compile_error!("stage 06 simd_kernels requires x86_64 (AVX-512/AVX2/SSE2) or aarch64 (NEON) SIMD");

/// Scans homogeneous unsigned relational edges `left <= right` (`strict == 0`)
/// or `left < right` (`strict == 1`) in 8-wide SIMD chunks, recording edge
/// indices whose upper bound (`hi[left]`) or lower bound (`lo[right]`) can
/// strictly tighten.
#[allow(clippy::too_many_arguments)]
pub(in crate::proofs::prove) fn scan_rel_edges_u64_simd(
    left_slots: &[u32],
    right_slots: &[u32],
    strict_flags: &[u8],
    lo_bounds: &[u64],
    hi_bounds: &[u64],
    out_hi_edges: &mut Vec<u32>,
    out_lo_edges: &mut Vec<u32>,
) {
    out_hi_edges.clear();
    out_lo_edges.clear();
    let total = left_slots.len();
    debug_assert_eq!(right_slots.len(), total);
    debug_assert_eq!(strict_flags.len(), total);
    if total == 0 || lo_bounds.is_empty() {
        return;
    }

    let mut chunk_start = 0usize;
    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(8);
        let mut hi_left = [0u64; 8];
        let mut hi_right = [0u64; 8];
        let mut lo_left = [0u64; 8];
        let mut lo_right = [0u64; 8];
        let mut steps = [0u64; 8];
        for lane in 0..active_lanes {
            let edge_index = chunk_start + lane;
            let left_slot = left_slots[edge_index] as usize;
            let right_slot = right_slots[edge_index] as usize;
            hi_left[lane] = hi_bounds[left_slot];
            hi_right[lane] = hi_bounds[right_slot];
            lo_left[lane] = lo_bounds[left_slot];
            lo_right[lane] = lo_bounds[right_slot];
            steps[lane] = u64::from(strict_flags[edge_index]);
        }
        // Padded lanes have `hi_left = hi_right = lo_left = lo_right = steps = 0`,
        // so neither `hi_right - 0 < hi_left` nor `lo_left + 0 > lo_right` ever triggers.
        let (hi_mask, lo_mask) =
            eval_rel_edge_chunk8_u64(&hi_left, &hi_right, &lo_left, &lo_right, &steps);
        let active_mask = if active_lanes == 8 {
            0xffu8
        } else {
            (1u8 << active_lanes) - 1
        };
        let mut hi_bits = hi_mask & active_mask;
        while hi_bits != 0 {
            let lane = hi_bits.trailing_zeros() as usize;
            out_hi_edges.push((chunk_start + lane) as u32);
            hi_bits &= hi_bits - 1;
        }
        let mut lo_bits = lo_mask & active_mask;
        while lo_bits != 0 {
            let lane = lo_bits.trailing_zeros() as usize;
            out_lo_edges.push((chunk_start + lane) as u32);
            lo_bits &= lo_bits - 1;
        }
        chunk_start += active_lanes;
    }
}

/// Signed `i64` twin of [`scan_rel_edges_u64_simd`].
#[allow(clippy::too_many_arguments)]
pub(in crate::proofs::prove) fn scan_rel_edges_i64_simd(
    left_slots: &[u32],
    right_slots: &[u32],
    strict_flags: &[u8],
    lo_bounds: &[i64],
    hi_bounds: &[i64],
    out_hi_edges: &mut Vec<u32>,
    out_lo_edges: &mut Vec<u32>,
) {
    out_hi_edges.clear();
    out_lo_edges.clear();
    let total = left_slots.len();
    debug_assert_eq!(right_slots.len(), total);
    debug_assert_eq!(strict_flags.len(), total);
    if total == 0 || lo_bounds.is_empty() {
        return;
    }

    let mut chunk_start = 0usize;
    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(8);
        let mut hi_left = [0i64; 8];
        let mut hi_right = [0i64; 8];
        let mut lo_left = [0i64; 8];
        let mut lo_right = [0i64; 8];
        let mut steps = [0i64; 8];
        for lane in 0..active_lanes {
            let edge_index = chunk_start + lane;
            let left_slot = left_slots[edge_index] as usize;
            let right_slot = right_slots[edge_index] as usize;
            hi_left[lane] = hi_bounds[left_slot];
            hi_right[lane] = hi_bounds[right_slot];
            lo_left[lane] = lo_bounds[left_slot];
            lo_right[lane] = lo_bounds[right_slot];
            steps[lane] = i64::from(strict_flags[edge_index]);
        }
        let (hi_mask, lo_mask) =
            eval_rel_edge_chunk8_i64(&hi_left, &hi_right, &lo_left, &lo_right, &steps);
        let active_mask = if active_lanes == 8 {
            0xffu8
        } else {
            (1u8 << active_lanes) - 1
        };
        let mut hi_bits = hi_mask & active_mask;
        while hi_bits != 0 {
            let lane = hi_bits.trailing_zeros() as usize;
            out_hi_edges.push((chunk_start + lane) as u32);
            hi_bits &= hi_bits - 1;
        }
        let mut lo_bits = lo_mask & active_mask;
        while lo_bits != 0 {
            let lane = lo_bits.trailing_zeros() as usize;
            out_lo_edges.push((chunk_start + lane) as u32);
            lo_bits &= lo_bits - 1;
        }
        chunk_start += active_lanes;
    }
}

/// Evaluates `N` unsigned interval comparisons (`lhs_hi < rhs_lo` or
/// `!strict && lhs_hi == rhs_lo`) in 8-wide SIMD, writing `1` or `0` to
/// `out_proved` and returning the total number of proved entries.
pub(in crate::proofs::prove) fn check_cmp_u64_batch_simd(
    lhs_hi: &[u64],
    rhs_lo: &[u64],
    strict: &[u8],
    out_proved: &mut [u8],
) -> usize {
    let total = lhs_hi.len();
    debug_assert_eq!(rhs_lo.len(), total);
    debug_assert_eq!(strict.len(), total);
    debug_assert_eq!(out_proved.len(), total);
    if total == 0 {
        return 0;
    }
    let mut proved_count = 0usize;
    let mut chunk_start = 0usize;
    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(8);
        let mut lhs_block = [0u64; 8];
        let mut rhs_block = [0u64; 8];
        let mut strict_block = [1u64; 8];
        lhs_block[..active_lanes].copy_from_slice(&lhs_hi[chunk_start..chunk_start + active_lanes]);
        rhs_block[..active_lanes].copy_from_slice(&rhs_lo[chunk_start..chunk_start + active_lanes]);
        for lane in 0..active_lanes {
            strict_block[lane] = u64::from(strict[chunk_start + lane]);
        }
        let mask = eval_cmp_chunk8_u64(&lhs_block, &rhs_block, &strict_block);
        for lane in 0..active_lanes {
            let proved = (mask >> lane) & 1;
            out_proved[chunk_start + lane] = proved;
            proved_count += usize::from(proved);
        }
        chunk_start += active_lanes;
    }
    proved_count
}

/// Signed `i64` twin of [`check_cmp_u64_batch_simd`].
pub(in crate::proofs::prove) fn check_cmp_i64_batch_simd(
    lhs_hi: &[i64],
    rhs_lo: &[i64],
    strict: &[u8],
    out_proved: &mut [u8],
) -> usize {
    let total = lhs_hi.len();
    debug_assert_eq!(rhs_lo.len(), total);
    debug_assert_eq!(strict.len(), total);
    debug_assert_eq!(out_proved.len(), total);
    if total == 0 {
        return 0;
    }
    let mut proved_count = 0usize;
    let mut chunk_start = 0usize;
    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(8);
        let mut lhs_block = [0i64; 8];
        let mut rhs_block = [0i64; 8];
        let mut strict_block = [1i64; 8];
        lhs_block[..active_lanes].copy_from_slice(&lhs_hi[chunk_start..chunk_start + active_lanes]);
        rhs_block[..active_lanes].copy_from_slice(&rhs_lo[chunk_start..chunk_start + active_lanes]);
        for lane in 0..active_lanes {
            strict_block[lane] = i64::from(strict[chunk_start + lane]);
        }
        let mask = eval_cmp_chunk8_i64(&lhs_block, &rhs_block, &strict_block);
        for lane in 0..active_lanes {
            let proved = (mask >> lane) & 1;
            out_proved[chunk_start + lane] = proved;
            proved_count += usize::from(proved);
        }
        chunk_start += active_lanes;
    }
    proved_count
}

/// Evaluates `N` unsigned overflow-free addition bounds `hi_a + hi_b <= limit`
/// (`hi_a <= limit && hi_b <= limit - hi_a`) in 8-wide SIMD.
pub(in crate::proofs::prove) fn check_math_add_u64_batch_simd(
    hi_a: &[u64],
    hi_b: &[u64],
    limits: &[u64],
    out_proved: &mut [u8],
) -> usize {
    let total = hi_a.len();
    debug_assert_eq!(hi_b.len(), total);
    debug_assert_eq!(limits.len(), total);
    debug_assert_eq!(out_proved.len(), total);
    if total == 0 {
        return 0;
    }
    let mut proved_count = 0usize;
    let mut chunk_start = 0usize;
    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(8);
        let mut a_block = [0u64; 8];
        let mut b_block = [0u64; 8];
        let mut lim_block = [0u64; 8];
        a_block[..active_lanes].copy_from_slice(&hi_a[chunk_start..chunk_start + active_lanes]);
        b_block[..active_lanes].copy_from_slice(&hi_b[chunk_start..chunk_start + active_lanes]);
        lim_block[..active_lanes].copy_from_slice(&limits[chunk_start..chunk_start + active_lanes]);
        let mask = eval_math_add_chunk8_u64(&a_block, &b_block, &lim_block);
        for lane in 0..active_lanes {
            let proved = (mask >> lane) & 1;
            out_proved[chunk_start + lane] = proved;
            proved_count += usize::from(proved);
        }
        chunk_start += active_lanes;
    }
    proved_count
}

/// Evaluates `N` unsigned underflow-free subtraction bounds `limit <= lo_a - hi_b`
/// (`hi_b <= lo_a && limit <= lo_a - hi_b`) in 8-wide SIMD.
pub(in crate::proofs::prove) fn check_math_sub_u64_batch_simd(
    lo_a: &[u64],
    hi_b: &[u64],
    limits: &[u64],
    out_proved: &mut [u8],
) -> usize {
    let total = lo_a.len();
    debug_assert_eq!(hi_b.len(), total);
    debug_assert_eq!(limits.len(), total);
    debug_assert_eq!(out_proved.len(), total);
    if total == 0 {
        return 0;
    }
    let mut proved_count = 0usize;
    let mut chunk_start = 0usize;
    while chunk_start < total {
        let active_lanes = (total - chunk_start).min(8);
        let mut a_block = [0u64; 8];
        let mut b_block = [0u64; 8];
        let mut lim_block = [0u64; 8];
        a_block[..active_lanes].copy_from_slice(&lo_a[chunk_start..chunk_start + active_lanes]);
        b_block[..active_lanes].copy_from_slice(&hi_b[chunk_start..chunk_start + active_lanes]);
        lim_block[..active_lanes].copy_from_slice(&limits[chunk_start..chunk_start + active_lanes]);
        let mask = eval_math_sub_chunk8_u64(&a_block, &b_block, &lim_block);
        for lane in 0..active_lanes {
            let proved = (mask >> lane) & 1;
            out_proved[chunk_start + lane] = proved;
            proved_count += usize::from(proved);
        }
        chunk_start += active_lanes;
    }
    proved_count
}

// --- Architecture-dispatched 8-lane core helpers ---

#[inline(always)]
fn eval_rel_edge_chunk8_u64(
    hi_left: &[u64; 8],
    hi_right: &[u64; 8],
    lo_left: &[u64; 8],
    lo_right: &[u64; 8],
    steps: &[u64; 8],
) -> (u8, u8) {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86ProverSimdTier::Avx512 => unsafe {
                x86_64_impl::rel_edge_chunk8_u64_avx512(hi_left, hi_right, lo_left, lo_right, steps)
            },
            X86ProverSimdTier::Avx2 => unsafe {
                x86_64_impl::rel_edge_chunk8_u64_avx2(hi_left, hi_right, lo_left, lo_right, steps)
            },
            X86ProverSimdTier::Sse2 => unsafe {
                x86_64_impl::rel_edge_chunk8_u64_sse2(hi_left, hi_right, lo_left, lo_right, steps)
            },
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        unsafe {
            aarch64_impl::rel_edge_chunk8_u64_neon(hi_left, hi_right, lo_left, lo_right, steps)
        }
    }
}

#[inline(always)]
fn eval_rel_edge_chunk8_i64(
    hi_left: &[i64; 8],
    hi_right: &[i64; 8],
    lo_left: &[i64; 8],
    lo_right: &[i64; 8],
    steps: &[i64; 8],
) -> (u8, u8) {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86ProverSimdTier::Avx512 => unsafe {
                x86_64_impl::rel_edge_chunk8_i64_avx512(hi_left, hi_right, lo_left, lo_right, steps)
            },
            X86ProverSimdTier::Avx2 => unsafe {
                x86_64_impl::rel_edge_chunk8_i64_avx2(hi_left, hi_right, lo_left, lo_right, steps)
            },
            X86ProverSimdTier::Sse2 => unsafe {
                x86_64_impl::rel_edge_chunk8_i64_sse2(hi_left, hi_right, lo_left, lo_right, steps)
            },
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        unsafe {
            aarch64_impl::rel_edge_chunk8_i64_neon(hi_left, hi_right, lo_left, lo_right, steps)
        }
    }
}

#[inline(always)]
fn eval_cmp_chunk8_u64(lhs_hi: &[u64; 8], rhs_lo: &[u64; 8], strict: &[u64; 8]) -> u8 {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86ProverSimdTier::Avx512 => unsafe {
                x86_64_impl::cmp_chunk8_u64_avx512(lhs_hi, rhs_lo, strict)
            },
            X86ProverSimdTier::Avx2 => unsafe {
                x86_64_impl::cmp_chunk8_u64_avx2(lhs_hi, rhs_lo, strict)
            },
            X86ProverSimdTier::Sse2 => unsafe {
                x86_64_impl::cmp_chunk8_u64_sse2(lhs_hi, rhs_lo, strict)
            },
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        unsafe { aarch64_impl::cmp_chunk8_u64_neon(lhs_hi, rhs_lo, strict) }
    }
}

#[inline(always)]
fn eval_cmp_chunk8_i64(lhs_hi: &[i64; 8], rhs_lo: &[i64; 8], strict: &[i64; 8]) -> u8 {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86ProverSimdTier::Avx512 => unsafe {
                x86_64_impl::cmp_chunk8_i64_avx512(lhs_hi, rhs_lo, strict)
            },
            X86ProverSimdTier::Avx2 => unsafe {
                x86_64_impl::cmp_chunk8_i64_avx2(lhs_hi, rhs_lo, strict)
            },
            X86ProverSimdTier::Sse2 => unsafe {
                x86_64_impl::cmp_chunk8_i64_sse2(lhs_hi, rhs_lo, strict)
            },
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        unsafe { aarch64_impl::cmp_chunk8_i64_neon(lhs_hi, rhs_lo, strict) }
    }
}

#[inline(always)]
fn eval_math_add_chunk8_u64(hi_a: &[u64; 8], hi_b: &[u64; 8], limits: &[u64; 8]) -> u8 {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86ProverSimdTier::Avx512 => unsafe {
                x86_64_impl::math_add_chunk8_u64_avx512(hi_a, hi_b, limits)
            },
            X86ProverSimdTier::Avx2 => unsafe {
                x86_64_impl::math_add_chunk8_u64_avx2(hi_a, hi_b, limits)
            },
            X86ProverSimdTier::Sse2 => unsafe {
                x86_64_impl::math_add_chunk8_u64_sse2(hi_a, hi_b, limits)
            },
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        unsafe { aarch64_impl::math_add_chunk8_u64_neon(hi_a, hi_b, limits) }
    }
}

#[inline(always)]
fn eval_math_sub_chunk8_u64(lo_a: &[u64; 8], hi_b: &[u64; 8], limits: &[u64; 8]) -> u8 {
    #[cfg(target_arch = "x86_64")]
    {
        match detect_x86_tier() {
            X86ProverSimdTier::Avx512 => unsafe {
                x86_64_impl::math_sub_chunk8_u64_avx512(lo_a, hi_b, limits)
            },
            X86ProverSimdTier::Avx2 => unsafe {
                x86_64_impl::math_sub_chunk8_u64_avx2(lo_a, hi_b, limits)
            },
            X86ProverSimdTier::Sse2 => unsafe {
                x86_64_impl::math_sub_chunk8_u64_sse2(lo_a, hi_b, limits)
            },
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        unsafe { aarch64_impl::math_sub_chunk8_u64_neon(lo_a, hi_b, limits) }
    }
}

// --- x86-64 AVX-512 / AVX2 / SSE2 implementations ---

#[cfg(target_arch = "x86_64")]
mod x86_64_impl {
    use std::arch::x86_64::*;

    #[target_feature(enable = "sse2")]
    #[inline]
    unsafe fn cmpgt_epu64_sse2_mask(left: __m128i, right: __m128i) -> u8 {
        let bias = _mm_set1_epi32(i32::MIN);
        let left_biased = _mm_xor_si128(left, bias);
        let right_biased = _mm_xor_si128(right, bias);
        let gt = _mm_cmpgt_epi32(left_biased, right_biased);
        let eq = _mm_cmpeq_epi32(left_biased, right_biased);
        let gt_lo_to_hi = _mm_shuffle_epi32::<0b10_10_00_00>(gt);
        let combined = _mm_or_si128(gt, _mm_and_si128(eq, gt_lo_to_hi));
        _mm_movemask_pd(_mm_castsi128_pd(combined)) as u8
    }

    #[target_feature(enable = "sse2")]
    #[inline]
    unsafe fn cmpgt_epi64_sse2_mask(left: __m128i, right: __m128i) -> u8 {
        let low_bias = _mm_set1_epi64x(0x0000_0000_8000_0000u64 as i64);
        let left_biased = _mm_xor_si128(left, low_bias);
        let right_biased = _mm_xor_si128(right, low_bias);
        let gt = _mm_cmpgt_epi32(left_biased, right_biased);
        let eq = _mm_cmpeq_epi32(left_biased, right_biased);
        let gt_lo_to_hi = _mm_shuffle_epi32::<0b10_10_00_00>(gt);
        let combined = _mm_or_si128(gt, _mm_and_si128(eq, gt_lo_to_hi));
        _mm_movemask_pd(_mm_castsi128_pd(combined)) as u8
    }

    #[target_feature(enable = "sse2")]
    #[inline]
    unsafe fn cmpeq_epi64_sse2_mask(left: __m128i, right: __m128i) -> u8 {
        let eq32 = _mm_cmpeq_epi32(left, right);
        let eq64 = _mm_and_si128(eq32, _mm_shuffle_epi32::<0b10_11_00_01>(eq32));
        _mm_movemask_pd(_mm_castsi128_pd(eq64)) as u8
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn rel_edge_chunk8_u64_avx512(
        hi_left: &[u64; 8],
        hi_right: &[u64; 8],
        lo_left: &[u64; 8],
        lo_right: &[u64; 8],
        steps: &[u64; 8],
    ) -> (u8, u8) {
        let hl = unsafe { _mm512_loadu_si512(hi_left.as_ptr().cast()) };
        let hr = unsafe { _mm512_loadu_si512(hi_right.as_ptr().cast()) };
        let ll = unsafe { _mm512_loadu_si512(lo_left.as_ptr().cast()) };
        let lr = unsafe { _mm512_loadu_si512(lo_right.as_ptr().cast()) };
        let st = unsafe { _mm512_loadu_si512(steps.as_ptr().cast()) };
        let max_u64 = _mm512_set1_epi64(-1i64);

        let hr_ge_step = _mm512_cmpge_epu64_mask(hr, st);
        let cand_hi = _mm512_sub_epi64(hr, st);
        let hi_mask = hr_ge_step & _mm512_cmplt_epu64_mask(cand_hi, hl);

        let max_minus_step = _mm512_sub_epi64(max_u64, st);
        let ll_ok = _mm512_cmple_epu64_mask(ll, max_minus_step);
        let cand_lo = _mm512_add_epi64(ll, st);
        let lo_mask = ll_ok & _mm512_cmpgt_epu64_mask(cand_lo, lr);

        (hi_mask, lo_mask)
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn rel_edge_chunk8_u64_avx2(
        hi_left: &[u64; 8],
        hi_right: &[u64; 8],
        lo_left: &[u64; 8],
        lo_right: &[u64; 8],
        steps: &[u64; 8],
    ) -> (u8, u8) {
        let sign_bias = _mm256_set1_epi64x(i64::MIN);
        let max_u64 = _mm256_set1_epi64x(-1i64);
        let mut hi_mask = 0u8;
        let mut lo_mask = 0u8;
        for half in 0..2 {
            let offset = half * 4;
            let hl = unsafe { _mm256_loadu_si256(hi_left.as_ptr().add(offset).cast()) };
            let hr = unsafe { _mm256_loadu_si256(hi_right.as_ptr().add(offset).cast()) };
            let ll = unsafe { _mm256_loadu_si256(lo_left.as_ptr().add(offset).cast()) };
            let lr = unsafe { _mm256_loadu_si256(lo_right.as_ptr().add(offset).cast()) };
            let st = unsafe { _mm256_loadu_si256(steps.as_ptr().add(offset).cast()) };

            let hr_b = _mm256_xor_si256(hr, sign_bias);
            let st_b = _mm256_xor_si256(st, sign_bias);
            let hl_b = _mm256_xor_si256(hl, sign_bias);
            let hr_lt_step = _mm256_cmpgt_epi64(st_b, hr_b);
            let cand_hi_b = _mm256_xor_si256(_mm256_sub_epi64(hr, st), sign_bias);
            let hi_imp = _mm256_andnot_si256(hr_lt_step, _mm256_cmpgt_epi64(hl_b, cand_hi_b));

            let max_minus_st_b = _mm256_xor_si256(_mm256_sub_epi64(max_u64, st), sign_bias);
            let ll_b = _mm256_xor_si256(ll, sign_bias);
            let lr_b = _mm256_xor_si256(lr, sign_bias);
            let ll_over = _mm256_cmpgt_epi64(ll_b, max_minus_st_b);
            let cand_lo_b = _mm256_xor_si256(_mm256_add_epi64(ll, st), sign_bias);
            let lo_imp = _mm256_andnot_si256(ll_over, _mm256_cmpgt_epi64(cand_lo_b, lr_b));

            let h_bits = _mm256_movemask_pd(_mm256_castsi256_pd(hi_imp)) as u8;
            let l_bits = _mm256_movemask_pd(_mm256_castsi256_pd(lo_imp)) as u8;
            hi_mask |= h_bits << offset;
            lo_mask |= l_bits << offset;
        }
        (hi_mask, lo_mask)
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn rel_edge_chunk8_u64_sse2(
        hi_left: &[u64; 8],
        hi_right: &[u64; 8],
        lo_left: &[u64; 8],
        lo_right: &[u64; 8],
        steps: &[u64; 8],
    ) -> (u8, u8) {
        let max_u64 = _mm_set1_epi64x(-1i64);
        let mut hi_mask = 0u8;
        let mut lo_mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let hl = unsafe { _mm_loadu_si128(hi_left.as_ptr().add(offset).cast()) };
            let hr = unsafe { _mm_loadu_si128(hi_right.as_ptr().add(offset).cast()) };
            let ll = unsafe { _mm_loadu_si128(lo_left.as_ptr().add(offset).cast()) };
            let lr = unsafe { _mm_loadu_si128(lo_right.as_ptr().add(offset).cast()) };
            let st = unsafe { _mm_loadu_si128(steps.as_ptr().add(offset).cast()) };

            let hr_lt_step = unsafe { cmpgt_epu64_sse2_mask(st, hr) };
            let cand_hi = _mm_sub_epi64(hr, st);
            let h_bits = !hr_lt_step & unsafe { cmpgt_epu64_sse2_mask(hl, cand_hi) };

            let max_minus_st = _mm_sub_epi64(max_u64, st);
            let ll_over = unsafe { cmpgt_epu64_sse2_mask(ll, max_minus_st) };
            let cand_lo = _mm_add_epi64(ll, st);
            let l_bits = !ll_over & unsafe { cmpgt_epu64_sse2_mask(cand_lo, lr) };

            hi_mask |= (h_bits & 3) << offset;
            lo_mask |= (l_bits & 3) << offset;
        }
        (hi_mask, lo_mask)
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn rel_edge_chunk8_i64_avx512(
        hi_left: &[i64; 8],
        hi_right: &[i64; 8],
        lo_left: &[i64; 8],
        lo_right: &[i64; 8],
        steps: &[i64; 8],
    ) -> (u8, u8) {
        let hl = unsafe { _mm512_loadu_si512(hi_left.as_ptr().cast()) };
        let hr = unsafe { _mm512_loadu_si512(hi_right.as_ptr().cast()) };
        let ll = unsafe { _mm512_loadu_si512(lo_left.as_ptr().cast()) };
        let lr = unsafe { _mm512_loadu_si512(lo_right.as_ptr().cast()) };
        let st = unsafe { _mm512_loadu_si512(steps.as_ptr().cast()) };
        let min_i64 = _mm512_set1_epi64(i64::MIN);
        let max_i64 = _mm512_set1_epi64(i64::MAX);

        let hr_ok = _mm512_cmpge_epi64_mask(hr, _mm512_add_epi64(min_i64, st));
        let cand_hi = _mm512_sub_epi64(hr, st);
        let hi_mask = hr_ok & _mm512_cmplt_epi64_mask(cand_hi, hl);

        let ll_ok = _mm512_cmple_epi64_mask(ll, _mm512_sub_epi64(max_i64, st));
        let cand_lo = _mm512_add_epi64(ll, st);
        let lo_mask = ll_ok & _mm512_cmpgt_epi64_mask(cand_lo, lr);

        (hi_mask, lo_mask)
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn rel_edge_chunk8_i64_avx2(
        hi_left: &[i64; 8],
        hi_right: &[i64; 8],
        lo_left: &[i64; 8],
        lo_right: &[i64; 8],
        steps: &[i64; 8],
    ) -> (u8, u8) {
        let min_i64 = _mm256_set1_epi64x(i64::MIN);
        let max_i64 = _mm256_set1_epi64x(i64::MAX);
        let mut hi_mask = 0u8;
        let mut lo_mask = 0u8;
        for half in 0..2 {
            let offset = half * 4;
            let hl = unsafe { _mm256_loadu_si256(hi_left.as_ptr().add(offset).cast()) };
            let hr = unsafe { _mm256_loadu_si256(hi_right.as_ptr().add(offset).cast()) };
            let ll = unsafe { _mm256_loadu_si256(lo_left.as_ptr().add(offset).cast()) };
            let lr = unsafe { _mm256_loadu_si256(lo_right.as_ptr().add(offset).cast()) };
            let st = unsafe { _mm256_loadu_si256(steps.as_ptr().add(offset).cast()) };

            let min_plus_st = _mm256_add_epi64(min_i64, st);
            let hr_under = _mm256_cmpgt_epi64(min_plus_st, hr);
            let cand_hi = _mm256_sub_epi64(hr, st);
            let hi_imp = _mm256_andnot_si256(hr_under, _mm256_cmpgt_epi64(hl, cand_hi));

            let max_minus_st = _mm256_sub_epi64(max_i64, st);
            let ll_over = _mm256_cmpgt_epi64(ll, max_minus_st);
            let cand_lo = _mm256_add_epi64(ll, st);
            let lo_imp = _mm256_andnot_si256(ll_over, _mm256_cmpgt_epi64(cand_lo, lr));

            let h_bits = _mm256_movemask_pd(_mm256_castsi256_pd(hi_imp)) as u8;
            let l_bits = _mm256_movemask_pd(_mm256_castsi256_pd(lo_imp)) as u8;
            hi_mask |= h_bits << offset;
            lo_mask |= l_bits << offset;
        }
        (hi_mask, lo_mask)
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn rel_edge_chunk8_i64_sse2(
        hi_left: &[i64; 8],
        hi_right: &[i64; 8],
        lo_left: &[i64; 8],
        lo_right: &[i64; 8],
        steps: &[i64; 8],
    ) -> (u8, u8) {
        let min_i64 = _mm_set1_epi64x(i64::MIN);
        let max_i64 = _mm_set1_epi64x(i64::MAX);
        let mut hi_mask = 0u8;
        let mut lo_mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let hl = unsafe { _mm_loadu_si128(hi_left.as_ptr().add(offset).cast()) };
            let hr = unsafe { _mm_loadu_si128(hi_right.as_ptr().add(offset).cast()) };
            let ll = unsafe { _mm_loadu_si128(lo_left.as_ptr().add(offset).cast()) };
            let lr = unsafe { _mm_loadu_si128(lo_right.as_ptr().add(offset).cast()) };
            let st = unsafe { _mm_loadu_si128(steps.as_ptr().add(offset).cast()) };

            let hr_under = unsafe { cmpgt_epi64_sse2_mask(_mm_add_epi64(min_i64, st), hr) };
            let cand_hi = _mm_sub_epi64(hr, st);
            let h_bits = !hr_under & unsafe { cmpgt_epi64_sse2_mask(hl, cand_hi) };

            let ll_over = unsafe { cmpgt_epi64_sse2_mask(ll, _mm_sub_epi64(max_i64, st)) };
            let cand_lo = _mm_add_epi64(ll, st);
            let l_bits = !ll_over & unsafe { cmpgt_epi64_sse2_mask(cand_lo, lr) };

            hi_mask |= (h_bits & 3) << offset;
            lo_mask |= (l_bits & 3) << offset;
        }
        (hi_mask, lo_mask)
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn cmp_chunk8_u64_avx512(
        lhs_hi: &[u64; 8],
        rhs_lo: &[u64; 8],
        strict: &[u64; 8],
    ) -> u8 {
        let lhs = unsafe { _mm512_loadu_si512(lhs_hi.as_ptr().cast()) };
        let rhs = unsafe { _mm512_loadu_si512(rhs_lo.as_ptr().cast()) };
        let st = unsafe { _mm512_loadu_si512(strict.as_ptr().cast()) };
        let lt = _mm512_cmplt_epu64_mask(lhs, rhs);
        let eq = _mm512_cmpeq_epu64_mask(lhs, rhs);
        let non_strict = _mm512_cmpeq_epi64_mask(st, _mm512_setzero_si512());
        lt | (eq & non_strict)
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn cmp_chunk8_u64_avx2(
        lhs_hi: &[u64; 8],
        rhs_lo: &[u64; 8],
        strict: &[u64; 8],
    ) -> u8 {
        let sign_bias = _mm256_set1_epi64x(i64::MIN);
        let zero = _mm256_setzero_si256();
        let mut mask = 0u8;
        for half in 0..2 {
            let offset = half * 4;
            let lhs = unsafe { _mm256_loadu_si256(lhs_hi.as_ptr().add(offset).cast()) };
            let rhs = unsafe { _mm256_loadu_si256(rhs_lo.as_ptr().add(offset).cast()) };
            let st = unsafe { _mm256_loadu_si256(strict.as_ptr().add(offset).cast()) };
            let lhs_b = _mm256_xor_si256(lhs, sign_bias);
            let rhs_b = _mm256_xor_si256(rhs, sign_bias);
            let lt = _mm256_cmpgt_epi64(rhs_b, lhs_b);
            let eq = _mm256_cmpeq_epi64(lhs, rhs);
            let non_strict = _mm256_cmpeq_epi64(st, zero);
            let ok = _mm256_or_si256(lt, _mm256_and_si256(eq, non_strict));
            mask |= (_mm256_movemask_pd(_mm256_castsi256_pd(ok)) as u8) << offset;
        }
        mask
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn cmp_chunk8_u64_sse2(
        lhs_hi: &[u64; 8],
        rhs_lo: &[u64; 8],
        strict: &[u64; 8],
    ) -> u8 {
        let zero = _mm_setzero_si128();
        let mut mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let lhs = unsafe { _mm_loadu_si128(lhs_hi.as_ptr().add(offset).cast()) };
            let rhs = unsafe { _mm_loadu_si128(rhs_lo.as_ptr().add(offset).cast()) };
            let st = unsafe { _mm_loadu_si128(strict.as_ptr().add(offset).cast()) };
            let lt = unsafe { cmpgt_epu64_sse2_mask(rhs, lhs) };
            let eq = unsafe { cmpeq_epi64_sse2_mask(lhs, rhs) };
            let non_strict = unsafe { cmpeq_epi64_sse2_mask(st, zero) };
            mask |= ((lt | (eq & non_strict)) & 3) << offset;
        }
        mask
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn cmp_chunk8_i64_avx512(
        lhs_hi: &[i64; 8],
        rhs_lo: &[i64; 8],
        strict: &[i64; 8],
    ) -> u8 {
        let lhs = unsafe { _mm512_loadu_si512(lhs_hi.as_ptr().cast()) };
        let rhs = unsafe { _mm512_loadu_si512(rhs_lo.as_ptr().cast()) };
        let st = unsafe { _mm512_loadu_si512(strict.as_ptr().cast()) };
        let lt = _mm512_cmplt_epi64_mask(lhs, rhs);
        let eq = _mm512_cmpeq_epi64_mask(lhs, rhs);
        let non_strict = _mm512_cmpeq_epi64_mask(st, _mm512_setzero_si512());
        lt | (eq & non_strict)
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn cmp_chunk8_i64_avx2(
        lhs_hi: &[i64; 8],
        rhs_lo: &[i64; 8],
        strict: &[i64; 8],
    ) -> u8 {
        let zero = _mm256_setzero_si256();
        let mut mask = 0u8;
        for half in 0..2 {
            let offset = half * 4;
            let lhs = unsafe { _mm256_loadu_si256(lhs_hi.as_ptr().add(offset).cast()) };
            let rhs = unsafe { _mm256_loadu_si256(rhs_lo.as_ptr().add(offset).cast()) };
            let st = unsafe { _mm256_loadu_si256(strict.as_ptr().add(offset).cast()) };
            let lt = _mm256_cmpgt_epi64(rhs, lhs);
            let eq = _mm256_cmpeq_epi64(lhs, rhs);
            let non_strict = _mm256_cmpeq_epi64(st, zero);
            let ok = _mm256_or_si256(lt, _mm256_and_si256(eq, non_strict));
            mask |= (_mm256_movemask_pd(_mm256_castsi256_pd(ok)) as u8) << offset;
        }
        mask
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn cmp_chunk8_i64_sse2(
        lhs_hi: &[i64; 8],
        rhs_lo: &[i64; 8],
        strict: &[i64; 8],
    ) -> u8 {
        let zero = _mm_setzero_si128();
        let mut mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let lhs = unsafe { _mm_loadu_si128(lhs_hi.as_ptr().add(offset).cast()) };
            let rhs = unsafe { _mm_loadu_si128(rhs_lo.as_ptr().add(offset).cast()) };
            let st = unsafe { _mm_loadu_si128(strict.as_ptr().add(offset).cast()) };
            let lt = unsafe { cmpgt_epi64_sse2_mask(rhs, lhs) };
            let eq = unsafe { cmpeq_epi64_sse2_mask(lhs, rhs) };
            let non_strict = unsafe { cmpeq_epi64_sse2_mask(st, zero) };
            mask |= ((lt | (eq & non_strict)) & 3) << offset;
        }
        mask
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn math_add_chunk8_u64_avx512(
        hi_a: &[u64; 8],
        hi_b: &[u64; 8],
        limits: &[u64; 8],
    ) -> u8 {
        let a = unsafe { _mm512_loadu_si512(hi_a.as_ptr().cast()) };
        let b = unsafe { _mm512_loadu_si512(hi_b.as_ptr().cast()) };
        let lim = unsafe { _mm512_loadu_si512(limits.as_ptr().cast()) };
        let a_ok = _mm512_cmple_epu64_mask(a, lim);
        let rem = _mm512_sub_epi64(lim, a);
        let b_ok = _mm512_cmple_epu64_mask(b, rem);
        a_ok & b_ok
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn math_add_chunk8_u64_avx2(
        hi_a: &[u64; 8],
        hi_b: &[u64; 8],
        limits: &[u64; 8],
    ) -> u8 {
        let sign_bias = _mm256_set1_epi64x(i64::MIN);
        let mut mask = 0u8;
        for half in 0..2 {
            let offset = half * 4;
            let a = unsafe { _mm256_loadu_si256(hi_a.as_ptr().add(offset).cast()) };
            let b = unsafe { _mm256_loadu_si256(hi_b.as_ptr().add(offset).cast()) };
            let lim = unsafe { _mm256_loadu_si256(limits.as_ptr().add(offset).cast()) };
            let a_gt_lim = _mm256_cmpgt_epi64(
                _mm256_xor_si256(a, sign_bias),
                _mm256_xor_si256(lim, sign_bias),
            );
            let rem = _mm256_sub_epi64(lim, a);
            let b_gt_rem = _mm256_cmpgt_epi64(
                _mm256_xor_si256(b, sign_bias),
                _mm256_xor_si256(rem, sign_bias),
            );
            let fail = _mm256_or_si256(a_gt_lim, b_gt_rem);
            let ok_bits = (!(_mm256_movemask_pd(_mm256_castsi256_pd(fail)) as u8)) & 0x0f;
            mask |= ok_bits << offset;
        }
        mask
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn math_add_chunk8_u64_sse2(
        hi_a: &[u64; 8],
        hi_b: &[u64; 8],
        limits: &[u64; 8],
    ) -> u8 {
        let mut mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let a = unsafe { _mm_loadu_si128(hi_a.as_ptr().add(offset).cast()) };
            let b = unsafe { _mm_loadu_si128(hi_b.as_ptr().add(offset).cast()) };
            let lim = unsafe { _mm_loadu_si128(limits.as_ptr().add(offset).cast()) };
            let a_gt_lim = unsafe { cmpgt_epu64_sse2_mask(a, lim) };
            let rem = _mm_sub_epi64(lim, a);
            let b_gt_rem = unsafe { cmpgt_epu64_sse2_mask(b, rem) };
            let ok_bits = (!(a_gt_lim | b_gt_rem)) & 3;
            mask |= ok_bits << offset;
        }
        mask
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
    pub(super) unsafe fn math_sub_chunk8_u64_avx512(
        lo_a: &[u64; 8],
        hi_b: &[u64; 8],
        limits: &[u64; 8],
    ) -> u8 {
        let a = unsafe { _mm512_loadu_si512(lo_a.as_ptr().cast()) };
        let b = unsafe { _mm512_loadu_si512(hi_b.as_ptr().cast()) };
        let lim = unsafe { _mm512_loadu_si512(limits.as_ptr().cast()) };
        let no_underflow = _mm512_cmple_epu64_mask(b, a);
        let diff = _mm512_sub_epi64(a, b);
        let lim_ok = _mm512_cmple_epu64_mask(lim, diff);
        no_underflow & lim_ok
    }

    #[target_feature(enable = "avx2")]
    pub(super) unsafe fn math_sub_chunk8_u64_avx2(
        lo_a: &[u64; 8],
        hi_b: &[u64; 8],
        limits: &[u64; 8],
    ) -> u8 {
        let sign_bias = _mm256_set1_epi64x(i64::MIN);
        let mut mask = 0u8;
        for half in 0..2 {
            let offset = half * 4;
            let a = unsafe { _mm256_loadu_si256(lo_a.as_ptr().add(offset).cast()) };
            let b = unsafe { _mm256_loadu_si256(hi_b.as_ptr().add(offset).cast()) };
            let lim = unsafe { _mm256_loadu_si256(limits.as_ptr().add(offset).cast()) };
            let underflow = _mm256_cmpgt_epi64(
                _mm256_xor_si256(b, sign_bias),
                _mm256_xor_si256(a, sign_bias),
            );
            let diff = _mm256_sub_epi64(a, b);
            let lim_gt = _mm256_cmpgt_epi64(
                _mm256_xor_si256(lim, sign_bias),
                _mm256_xor_si256(diff, sign_bias),
            );
            let fail = _mm256_or_si256(underflow, lim_gt);
            let ok_bits = (!(_mm256_movemask_pd(_mm256_castsi256_pd(fail)) as u8)) & 0x0f;
            mask |= ok_bits << offset;
        }
        mask
    }

    #[target_feature(enable = "sse2")]
    pub(super) unsafe fn math_sub_chunk8_u64_sse2(
        lo_a: &[u64; 8],
        hi_b: &[u64; 8],
        limits: &[u64; 8],
    ) -> u8 {
        let mut mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let a = unsafe { _mm_loadu_si128(lo_a.as_ptr().add(offset).cast()) };
            let b = unsafe { _mm_loadu_si128(hi_b.as_ptr().add(offset).cast()) };
            let lim = unsafe { _mm_loadu_si128(limits.as_ptr().add(offset).cast()) };
            let underflow = unsafe { cmpgt_epu64_sse2_mask(b, a) };
            let diff = _mm_sub_epi64(a, b);
            let lim_gt = unsafe { cmpgt_epu64_sse2_mask(lim, diff) };
            let ok_bits = (!(underflow | lim_gt)) & 3;
            mask |= ok_bits << offset;
        }
        mask
    }
}

// --- AArch64 NEON implementations ---

#[cfg(target_arch = "aarch64")]
mod aarch64_impl {
    use std::arch::aarch64::*;

    #[inline]
    #[target_feature(enable = "neon")]
    unsafe fn mask2_from_u64x2(vec: uint64x2_t) -> u8 {
        let low = vgetq_lane_u64::<0>(vec) & 1;
        let high = (vgetq_lane_u64::<1>(vec) & 1) << 1;
        (low | high) as u8
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn rel_edge_chunk8_u64_neon(
        hi_left: &[u64; 8],
        hi_right: &[u64; 8],
        lo_left: &[u64; 8],
        lo_right: &[u64; 8],
        steps: &[u64; 8],
    ) -> (u8, u8) {
        let max_u64 = vdupq_n_u64(u64::MAX);
        let mut hi_mask = 0u8;
        let mut lo_mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let hl = unsafe { vld1q_u64(hi_left.as_ptr().add(offset)) };
            let hr = unsafe { vld1q_u64(hi_right.as_ptr().add(offset)) };
            let ll = unsafe { vld1q_u64(lo_left.as_ptr().add(offset)) };
            let lr = unsafe { vld1q_u64(lo_right.as_ptr().add(offset)) };
            let st = unsafe { vld1q_u64(steps.as_ptr().add(offset)) };

            let hr_ge_st = vcgeq_u64(hr, st);
            let cand_hi = vsubq_u64(hr, st);
            let hi_imp = vandq_u64(hr_ge_st, vcltq_u64(cand_hi, hl));

            let ll_ok = vcleq_u64(ll, vsubq_u64(max_u64, st));
            let cand_lo = vaddq_u64(ll, st);
            let lo_imp = vandq_u64(ll_ok, vcgtq_u64(cand_lo, lr));

            hi_mask |= unsafe { mask2_from_u64x2(hi_imp) } << offset;
            lo_mask |= unsafe { mask2_from_u64x2(lo_imp) } << offset;
        }
        (hi_mask, lo_mask)
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn rel_edge_chunk8_i64_neon(
        hi_left: &[i64; 8],
        hi_right: &[i64; 8],
        lo_left: &[i64; 8],
        lo_right: &[i64; 8],
        steps: &[i64; 8],
    ) -> (u8, u8) {
        let min_i64 = vdupq_n_s64(i64::MIN);
        let max_i64 = vdupq_n_s64(i64::MAX);
        let mut hi_mask = 0u8;
        let mut lo_mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let hl = unsafe { vld1q_s64(hi_left.as_ptr().add(offset)) };
            let hr = unsafe { vld1q_s64(hi_right.as_ptr().add(offset)) };
            let ll = unsafe { vld1q_s64(lo_left.as_ptr().add(offset)) };
            let lr = unsafe { vld1q_s64(lo_right.as_ptr().add(offset)) };
            let st = unsafe { vld1q_s64(steps.as_ptr().add(offset)) };

            let hr_ok = vcgeq_s64(hr, vaddq_s64(min_i64, st));
            let cand_hi = vsubq_s64(hr, st);
            let hi_imp = vandq_u64(hr_ok, vcltq_s64(cand_hi, hl));

            let ll_ok = vcleq_s64(ll, vsubq_s64(max_i64, st));
            let cand_lo = vaddq_s64(ll, st);
            let lo_imp = vandq_u64(ll_ok, vcgtq_s64(cand_lo, lr));

            hi_mask |= unsafe { mask2_from_u64x2(hi_imp) } << offset;
            lo_mask |= unsafe { mask2_from_u64x2(lo_imp) } << offset;
        }
        (hi_mask, lo_mask)
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn cmp_chunk8_u64_neon(
        lhs_hi: &[u64; 8],
        rhs_lo: &[u64; 8],
        strict: &[u64; 8],
    ) -> u8 {
        let zero = vdupq_n_u64(0);
        let mut mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let lhs = unsafe { vld1q_u64(lhs_hi.as_ptr().add(offset)) };
            let rhs = unsafe { vld1q_u64(rhs_lo.as_ptr().add(offset)) };
            let st = unsafe { vld1q_u64(strict.as_ptr().add(offset)) };
            let lt = vcltq_u64(lhs, rhs);
            let eq = vceqq_u64(lhs, rhs);
            let non_strict = vceqq_u64(st, zero);
            let ok = vorrq_u64(lt, vandq_u64(eq, non_strict));
            mask |= unsafe { mask2_from_u64x2(ok) } << offset;
        }
        mask
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn cmp_chunk8_i64_neon(
        lhs_hi: &[i64; 8],
        rhs_lo: &[i64; 8],
        strict: &[i64; 8],
    ) -> u8 {
        let zero = vdupq_n_s64(0);
        let mut mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let lhs = unsafe { vld1q_s64(lhs_hi.as_ptr().add(offset)) };
            let rhs = unsafe { vld1q_s64(rhs_lo.as_ptr().add(offset)) };
            let st = unsafe { vld1q_s64(strict.as_ptr().add(offset)) };
            let lt = vcltq_s64(lhs, rhs);
            let eq = vceqq_s64(lhs, rhs);
            let non_strict = vceqq_s64(st, zero);
            let ok = vorrq_u64(lt, vandq_u64(eq, non_strict));
            mask |= unsafe { mask2_from_u64x2(ok) } << offset;
        }
        mask
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn math_add_chunk8_u64_neon(
        hi_a: &[u64; 8],
        hi_b: &[u64; 8],
        limits: &[u64; 8],
    ) -> u8 {
        let mut mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let a = unsafe { vld1q_u64(hi_a.as_ptr().add(offset)) };
            let b = unsafe { vld1q_u64(hi_b.as_ptr().add(offset)) };
            let lim = unsafe { vld1q_u64(limits.as_ptr().add(offset)) };
            let a_ok = vcleq_u64(a, lim);
            let rem = vsubq_u64(lim, a);
            let b_ok = vcleq_u64(b, rem);
            mask |= unsafe { mask2_from_u64x2(vandq_u64(a_ok, b_ok)) } << offset;
        }
        mask
    }

    #[target_feature(enable = "neon")]
    pub(super) unsafe fn math_sub_chunk8_u64_neon(
        lo_a: &[u64; 8],
        hi_b: &[u64; 8],
        limits: &[u64; 8],
    ) -> u8 {
        let mut mask = 0u8;
        for pair in 0..4 {
            let offset = pair * 2;
            let a = unsafe { vld1q_u64(lo_a.as_ptr().add(offset)) };
            let b = unsafe { vld1q_u64(hi_b.as_ptr().add(offset)) };
            let lim = unsafe { vld1q_u64(limits.as_ptr().add(offset)) };
            let no_underflow = vcleq_u64(b, a);
            let diff = vsubq_u64(a, b);
            let lim_ok = vcleq_u64(lim, diff);
            mask |= unsafe { mask2_from_u64x2(vandq_u64(no_underflow, lim_ok)) } << offset;
        }
        mask
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn u64_and_i64_rel_edge_scans_handle_boundaries_and_odd_counts() {
        // Unsigned edge cases: 0, 1, u64::MAX - 1, u64::MAX.
        let lo_u64 = [0u64, 0, u64::MAX, 10, 5, 0, 100, 0, 7];
        let hi_u64 = [u64::MAX, 0, u64::MAX, 20, 10, 0, 200, u64::MAX, 9];
        // Edge 0: 0 < 2 -> hi[0] improves to u64::MAX - 1; lo[2] stays u64::MAX (no wrap!).
        // Edge 1: 0 < 1 -> hi[1]==0 cannot subtract 1 (no wrap!); lo[1] improves to 1.
        // Edge 2: 2 < 0 -> hi[0]==u64::MAX so hi[2] improves to u64::MAX - 1; lo[2]==u64::MAX cannot add 1 (no wrap!).
        // Edge 3: 3 <= 4 -> hi[3] (20) improves to 10; lo[4] (5) improves to 10.
        // Edge 4: 4 < 3 -> hi[4] (10) does not improve (20-1=19); lo[3] (10) stays 10 (5+1=6).
        // Edge 5: 6 < 7 -> hi[6] stays 200 (u64::MAX-1 > 200); lo[7] improves to 101.
        // Edge 6: 8 < 5 -> hi[5]==0 cannot subtract 1; lo[5] improves to 8.
        // Edge 7: 7 <= 8 -> hi[7] improves to 9; lo[8] stays 7.
        // Edge 8: 0 <= 3 -> hi[0] improves to 20; lo[3] stays 10.
        let left = [0u32, 0, 2, 3, 4, 6, 8, 7, 0];
        let right = [2u32, 1, 0, 4, 3, 7, 5, 8, 3];
        let strict = [1u8, 1, 1, 0, 1, 1, 1, 0, 0];
        let mut out_hi = Vec::new();
        let mut out_lo = Vec::new();
        scan_rel_edges_u64_simd(
            &left,
            &right,
            &strict,
            &lo_u64,
            &hi_u64,
            &mut out_hi,
            &mut out_lo,
        );
        assert_eq!(out_hi, vec![0, 2, 3, 7, 8]);
        assert_eq!(out_lo, vec![1, 3, 5, 6]);

        // Signed edge cases: i64::MIN, i64::MAX, -1, 0, 1.
        let lo_i64 = [i64::MIN, -10, i64::MAX, 0, -5];
        let hi_i64 = [i64::MAX, i64::MIN, i64::MAX, 5, 10];
        let left_s = [0u32, 0, 2, 3, 4];
        let right_s = [2u32, 1, 0, 4, 3];
        let strict_s = [1u8, 1, 1, 0, 1];
        scan_rel_edges_i64_simd(
            &left_s,
            &right_s,
            &strict_s,
            &lo_i64,
            &hi_i64,
            &mut out_hi,
            &mut out_lo,
        );
        // Edge 0 (0 < 2): hi[0] improves to i64::MAX-1; lo[2] already MAX.
        // Edge 1 (0 < 1): hi[1]==MIN cannot sub 1; lo[0]+1 = MIN+1 <= -10 -> no lo improvement.
        // Edge 2 (2 < 0): hi[2] improves to MAX-1; lo[2]==MAX cannot add 1.
        // Edge 3 (3 <= 4): hi[3]=5 <= 10 (no); lo[4]=-5 < 0 -> lo improves to 0.
        // Edge 4 (4 < 3): hi[4]=10 > 4 -> hi improves to 4; lo[3]=0 > -4 -> no.
        assert_eq!(out_hi, vec![0, 2, 4]);
        assert_eq!(out_lo, vec![3]);
    }

    #[test]
    fn cmp_and_math_batch_kernels_match_exact_arithmetic() {
        let lhs_u = [0u64, 5, 5, u64::MAX, u64::MAX - 1, 10, 0, 7, 100];
        let rhs_u = [0u64, 5, 5, u64::MAX, u64::MAX, 9, 1, 7, 99];
        let strict = [0u8, 0, 1, 0, 1, 0, 1, 1, 0];
        let mut out = vec![0u8; lhs_u.len()];
        let count = check_cmp_u64_batch_simd(&lhs_u, &rhs_u, &strict, &mut out);
        assert_eq!(out, vec![1, 1, 0, 1, 1, 0, 1, 0, 0]);
        assert_eq!(count, 5);

        let lhs_i = [i64::MIN, -5, -5, i64::MAX, -1, 0, 10, i64::MAX - 1, 5];
        let rhs_i = [i64::MIN, -5, -4, i64::MAX, 0, -1, 9, i64::MAX, 5];
        let strict_i = [0u8, 1, 1, 0, 1, 0, 0, 1, 0];
        let count_i = check_cmp_i64_batch_simd(&lhs_i, &rhs_i, &strict_i, &mut out);
        assert_eq!(out, vec![1, 0, 1, 1, 1, 0, 0, 1, 1]);
        assert_eq!(count_i, 6);

        let hi_a = [u64::MAX - 1, u64::MAX, 10, 10, 0, u64::MAX, 5, 100, 1];
        let hi_b = [1u64, 1, 5, 6, u64::MAX, 0, 5, 1, u64::MAX];
        let lim = [
            u64::MAX,
            u64::MAX,
            15,
            15,
            u64::MAX,
            u64::MAX,
            9,
            101,
            u64::MAX,
        ];
        let add_ok = check_math_add_u64_batch_simd(&hi_a, &hi_b, &lim, &mut out);
        assert_eq!(out, vec![1, 0, 1, 0, 1, 1, 0, 1, 0]);
        assert_eq!(add_ok, 5);

        let lo_a = [10u64, 10, 5, 0, u64::MAX, u64::MAX, 1, 20, 7];
        let sub_b = [10u64, 11, 2, 0, 1, u64::MAX, 0, 5, 3];
        let sub_lim = [0u64, 0, 3, 0, u64::MAX - 1, 0, 2, 16, 4];
        let sub_ok = check_math_sub_u64_batch_simd(&lo_a, &sub_b, &sub_lim, &mut out);
        assert_eq!(out, vec![1, 0, 1, 1, 1, 1, 0, 0, 1]);
        assert_eq!(sub_ok, 6);
    }
}
