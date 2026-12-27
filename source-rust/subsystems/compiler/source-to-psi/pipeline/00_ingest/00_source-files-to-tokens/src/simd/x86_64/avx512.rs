// AVX-512 / VBMI2 Stage 00 scan and token compaction kernels.

use super::*;

#[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
#[inline]
unsafe fn operator_continuations_compact_avx512(
    code: __m512i,
    active_mask: u64,
    bytes: &[u8],
    chunk_start: usize,
    op_first_64: __m512i,
    op_second_64: __m512i,
    zero: __m512i,
    op_triple_vec: __m512i,
) -> Option<u64> {
    unsafe {
        let first = std::arch::x86_64::_mm512_shuffle_epi8(op_first_64, code);
        let second = std::arch::x86_64::_mm512_shuffle_epi8(op_second_64, code);
        let second_next_128 = std::arch::x86_64::_mm512_alignr_epi64::<2>(zero, second);
        let second_shift_1 = std::arch::x86_64::_mm512_alignr_epi8::<1>(second_next_128, second);
        let classes = _mm512_and_si512(first, second_shift_1);
        let active_pair = active_mask & (active_mask >> 1);
        let pair_mask = _mm512_test_epi8_mask(classes, classes) & active_pair;
        let triple_candidates = _mm512_test_epi8_mask(classes, op_triple_vec) & active_pair;
        if (triple_candidates | (pair_mask & (pair_mask << 1))) == 0 {
            Some(pair_mask << 1)
        } else {
            resolve_triple_op_scalar(
                bytes.as_ptr(),
                bytes.len(),
                chunk_start,
                pair_mask,
                triple_candidates,
                0,
            )
        }
    }
}

/// Exact float-boundary check operating on already-loaded `chunk_bytes` and compact masks.
#[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
#[inline]
unsafe fn has_real_float_boundary_avx512_compact(
    bytes_ptr: *const u8,
    source_len: usize,
    chunk_start: usize,
    active_mask: u64,
    chunk_bytes: __m512i,
    ident_mask: u64,
    float_adj_mask: u64,
    float_punct_mask: u64,
    previous_byte_class: u8,
) -> bool {
    unsafe {
        let zero = _mm512_setzero_si512();
        let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
        let prev_float_punct = ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
        let dot_mask =
            _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'.' as i8)) & active_mask;
        let prev_dot = u64::from(
            prev_float_punct != 0 && chunk_start > 0 && *bytes_ptr.add(chunk_start - 1) == b'.',
        );
        if (dot_mask | prev_dot) != 0 {
            let digit_mask =
                float_adj_mask & !_mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'_' as i8));
            if (prev_dot & (digit_mask & 1)) != 0 {
                return true;
            }
            if dot_mask != 0 {
                let next_byte = if chunk_start + 64 < source_len {
                    *bytes_ptr.add(chunk_start + 64)
                } else {
                    0
                };
                let next_is_digit = u64::from(next_byte.is_ascii_digit()) << 63;
                let next_is_dot = u64::from(next_byte == b'.') << 63;
                let next_is_ident_start =
                    u64::from(next_byte.is_ascii_alphabetic() || next_byte == b'_') << 63;
                let ident_start_mask = ident_mask & !digit_mask;

                let adjacent_dots = dot_mask & ((dot_mask << 1) | prev_dot);
                let triple_dots = adjacent_dots & ((dot_mask << 2) | (prev_dot << 1));
                if triple_dots != 0 {
                    return true;
                }
                let leading_dot_float =
                    (dot_mask & !adjacent_dots) & ((digit_mask >> 1) | next_is_digit);
                let after_dot_non_float =
                    (dot_mask >> 1) | next_is_dot | (ident_start_mask >> 1) | next_is_ident_start;
                let trailing_dot_float =
                    dot_mask & ((float_adj_mask << 1) | prev_float_adj) & !after_dot_non_float;
                if (leading_dot_float | trailing_dot_float) != 0 {
                    return true;
                }
            }
        }
        if float_punct_mask != 0 && (float_adj_mask | prev_float_adj) != 0 {
            let sign_mask = _mm512_cmpeq_epi8_mask(
                _mm512_and_si512(
                    _mm512_sub_epi8(chunk_bytes, _mm512_set1_epi8(b'+' as i8)),
                    _mm512_set1_epi8(0xFDu8 as i8),
                ),
                zero,
            ) & active_mask;
            if sign_mask != 0 {
                let exp_mask = _mm512_cmpeq_epi8_mask(
                    _mm512_or_si512(chunk_bytes, _mm512_set1_epi8(0x20)),
                    _mm512_set1_epi8(b'e' as i8),
                ) & active_mask;
                let prev_exp =
                    u64::from(chunk_start > 0 && (*bytes_ptr.add(chunk_start - 1) | 0x20) == b'e');
                if (sign_mask & ((exp_mask << 1) | prev_exp)) != 0 {
                    return true;
                }
            }
        }
        false
    }
}

/// Cold exact float-boundary check (per `literals/numbers.rs`):
/// Returns `true` only if this 64-byte chunk genuinely has a float/exponent boundary
/// (`.5`, `1.`, `1.5`, `...`, or `e+`/`e-`) that needs the scalar bridge; returns `false`
/// for false positives like `0..64`, `v0.field`, `i+1`, `n-1`, `-1u64`.
#[cold]
#[inline(never)]
#[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
unsafe fn has_real_float_boundary_avx512_cold(
    bytes_ptr: *const u8,
    source_len: usize,
    chunk_start: usize,
    active_mask: u64,
    float_adj_mask: u64,
    float_punct_mask: u64,
    previous_byte_class: u8,
) -> bool {
    unsafe {
        let chunk_bytes = _mm512_loadu_si512(bytes_ptr.add(chunk_start).cast());
        let non_ascii_mask = _mm512_movepi8_mask(chunk_bytes);
        let cls_lo = _mm512_loadu_si512(COMPACT_CLASS_LO.0.as_ptr().cast());
        let cls_hi = _mm512_loadu_si512(COMPACT_CLASS_HI.0.as_ptr().cast());
        let code = _mm512_maskz_permutex2var_epi8(!non_ascii_mask, cls_lo, chunk_bytes, cls_hi);
        let ident_mask =
            std::arch::x86_64::_mm512_cmplt_epi8_mask(code, _mm512_set1_epi8(COMPACT_WS as i8))
                & active_mask;
        has_real_float_boundary_avx512_compact(
            bytes_ptr,
            source_len,
            chunk_start,
            active_mask,
            chunk_bytes,
            ident_mask,
            float_adj_mask,
            float_punct_mask,
            previous_byte_class,
        )
    }
}

#[derive(Clone, Copy)]
enum CleanExit {
    Special,
    Bail,
    CheckFloat,
    CheckTriple,
    CheckRadix,
}

/// Software-pipelined, call-free, in-frame Zen 4 AVX-512 VBMI clean-chunk loop:
/// Overlaps chunk `cidx + 1`'s load + single `vpermt2b` + dual `vpshufb` behind chunk `cidx`'s
/// mask/store/popcnt work, derives cross-chunk `boundary_op_cont` directly from `os_next`
/// (`pm >> 63`) with zero `OP_FIRST_256`/`OP_SECOND_256`/`ASCII_CLASS_256` loads inside the
/// hot loop, and performs zero throwaway work on special/edge transitions.
#[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
#[inline]
unsafe fn scan_clean_run_avx512<const WITH_NON_TRIVIA: bool>(
    bytes_ptr: *const u8,
    full_chunks: usize,
    out_ptr: *mut u64,
    non_trivia_ptr: *mut u64,
    chunk_idx: &mut usize,
    token_count: &mut usize,
    non_trivia_count: &mut usize,
    previous_byte_class: &mut u8,
) -> CleanExit {
    unsafe {
        let cls_lo = _mm512_loadu_si512(COMPACT_CLASS_LO.0.as_ptr().cast());
        let cls_hi = _mm512_loadu_si512(COMPACT_CLASS_HI.0.as_ptr().cast());
        let op_first_64 = _mm512_loadu_si512(COMPACT_OP_FIRST_64.0.as_ptr().cast());
        let op_second_64 = _mm512_loadu_si512(COMPACT_OP_SECOND_64.0.as_ptr().cast());

        let zero = _mm512_setzero_si512();
        let fa_vec = _mm512_set1_epi8(COMPACT_FA as i8);
        let ws_vec = _mm512_set1_epi8(COMPACT_WS as i8);
        let four_vec = _mm512_set1_epi8(4);
        let op_triple_vec = _mm512_set1_epi8((OP_RANGE | OP_SHIFT) as i8);
        let zero_char_vec = _mm512_set1_epi8(b'0' as i8);
        let case_bit_vec = _mm512_set1_epi8(0x20);
        let b_char_vec = _mm512_set1_epi8(b'b' as i8);
        let o_char_vec = _mm512_set1_epi8(b'o' as i8);

        let mut cidx = *chunk_idx;
        let mut tcnt = *token_count;
        let mut ncnt = *non_trivia_count;
        let mut prev_cls = *previous_byte_class;
        if cidx >= full_chunks {
            return CleanExit::Special;
        }

        // Prologue: classify chunk `cidx` and resolve entry `boundary_op_cont` ONCE.
        let mut chunk_ptr = bytes_ptr.add(cidx * 64);
        let mut chunk_vec = _mm512_loadu_si512(chunk_ptr.cast());
        let na0 = _mm512_movepi8_mask(chunk_vec);
        let mut code = _mm512_maskz_permutex2var_epi8(!na0, cls_lo, chunk_vec, cls_hi);
        if _mm512_cmpeq_epi8_mask(code, zero) != 0 {
            return CleanExit::Special;
        }
        let mut boundary_op_cont = 0u64;
        if (prev_cls & (CLS_MM | CLS_COLON)) != 0 {
            let first_byte = *chunk_ptr;
            let first_cls = *ASCII_CLASS_256.get_unchecked(first_byte as usize);
            if (first_cls & (CLS_MM | CLS_COLON)) != 0 {
                let matched = *OP_FIRST_256.get_unchecked(*bytes_ptr.add(cidx * 64 - 1) as usize)
                    & *OP_SECOND_256.get_unchecked(first_byte as usize);
                if matched != 0 {
                    if (matched & (OP_RANGE | OP_SHIFT)) != 0 {
                        return CleanExit::Bail;
                    }
                    boundary_op_cont = 1u64;
                }
            }
        }
        let mut of = std::arch::x86_64::_mm512_shuffle_epi8(op_first_64, code);
        let mut os = std::arch::x86_64::_mm512_shuffle_epi8(op_second_64, code);
        let mut prev_ws = (prev_cls & CLS_WS) as u64;
        let mut prev_id = ((prev_cls & CLS_IDENT) >> 1) as u64;
        let mut prev_fa = ((prev_cls & CLS_FLOAT_ADJ) >> 4) as u64;
        let mut prev_fp = ((prev_cls & CLS_FLOAT_PUNCT) >> 6) as u64;
        let restore_exit_prev_cls = |chunk_ptr: *const u8,
                                     cidx: usize,
                                     entry_cidx: usize,
                                     entry_prev_cls: u8,
                                     boundary_op_cont: u64|
         -> u8 {
            if cidx <= entry_cidx {
                entry_prev_cls
            } else {
                let cls = *ASCII_CLASS_256.get_unchecked(*chunk_ptr.sub(1) as usize);
                if boundary_op_cont != 0 {
                    // Cross-chunk operator starts at `ptr[-1]`; keep `CLS_MM | CLS_COLON`
                    // so `resolve_clean_edge_avx512` re-derives `boundary_op_cont == 1`.
                    cls
                } else {
                    // No cross-chunk operator starts at `ptr[-1]`; clear `CLS_MM | CLS_COLON`
                    // so a completed pair ending at `ptr[-1]` cannot spuriously pair with `ptr[0]`.
                    cls & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
                }
            }
        };
        let entry_cidx = cidx;
        let entry_prev_cls = prev_cls;
        let mut exit = CleanExit::Special;

        // Software-pipelined body: overlap loading + classifying `cidx + 1` with finishing `cidx`.
        // Keep `fa/ws/id/fp/mc` + `float_cand` ahead of `oc/pm/tc` so `code_cur` executes with
        // zero stall while `b_next -> vpermt2b -> vpshufb` stays in flight.
        while cidx + 1 < full_chunks {
            let next_ptr = chunk_ptr.add(64);
            let b_next = _mm512_loadu_si512(next_ptr.cast());
            let na_next = _mm512_movepi8_mask(b_next);
            let code_next = _mm512_maskz_permutex2var_epi8(!na_next, cls_lo, b_next, cls_hi);
            let next_special = _mm512_cmpeq_epi8_mask(code_next, zero) != 0;
            let of_next = std::arch::x86_64::_mm512_shuffle_epi8(op_first_64, code_next);
            let os_next = std::arch::x86_64::_mm512_shuffle_epi8(op_second_64, code_next);

            let fa = _mm512_cmpeq_epi8_mask(code, fa_vec);
            let ws = _mm512_cmpeq_epi8_mask(code, ws_vec);
            let id = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec);
            let fp = _mm512_cmplt_epu8_mask(code, four_vec);
            let mc = !_mm512_movepi8_mask(code);

            let float_cand = (fp & ((fa << 1) | prev_fa))
                | (fa & ((fp << 1) | prev_fp))
                | (fp & (id << 1) & ((fa << 2) | (prev_fa << 1)))
                | (fp & prev_id);
            if float_cand != 0 {
                let dot_mask = _mm512_cmpeq_epi8_mask(code, _mm512_set1_epi8(3));
                let sign_mask = fp & !dot_mask;
                let mut real_float = false;
                if dot_mask != 0 {
                    if (dot_mask & (1u64 << 63)) != 0
                        || (prev_fp != 0 && ((dot_mask | fa) & 1) != 0)
                    {
                        real_float = true;
                    } else {
                        let digit_mask =
                            fa & !_mm512_cmpeq_epi8_mask(chunk_vec, _mm512_set1_epi8(b'_' as i8));
                        let ident_start_mask = id & !digit_mask;
                        let adjacent_dots = dot_mask & (dot_mask << 1);
                        let triple_dots = adjacent_dots & (dot_mask << 2);
                        let leading_dot_float = (dot_mask & !adjacent_dots) & (digit_mask >> 1);
                        let after_dot_non_float = (dot_mask >> 1) | (ident_start_mask >> 1);
                        let trailing_dot_float =
                            dot_mask & ((fa << 1) | prev_fa) & !after_dot_non_float;
                        if (triple_dots | leading_dot_float | trailing_dot_float) != 0 {
                            real_float = true;
                        }
                    }
                }
                if !real_float && sign_mask != 0 {
                    if prev_id != 0 && (sign_mask & 1) != 0 {
                        real_float = true;
                    } else {
                        let exp_mask = _mm512_cmpeq_epi8_mask(
                            _mm512_or_si512(chunk_vec, case_bit_vec),
                            _mm512_set1_epi8(b'e' as i8),
                        );
                        if (sign_mask & (exp_mask << 1)) != 0 {
                            real_float = true;
                        }
                    }
                }
                if real_float {
                    *chunk_idx = cidx;
                    *token_count = tcnt;
                    *non_trivia_count = ncnt;
                    *previous_byte_class = restore_exit_prev_cls(
                        chunk_ptr,
                        cidx,
                        entry_cidx,
                        entry_prev_cls,
                        boundary_op_cont,
                    );
                    return CleanExit::CheckFloat;
                }
            }

            // Exact cross-chunk operator shift using already-loaded `os_next`!
            // When `next_special`, special bytes have `os_next == 0`, so `oc[63] == 0`.
            let os_hi = std::arch::x86_64::_mm512_alignr_epi64::<2>(os_next, os);
            let os_s1 = std::arch::x86_64::_mm512_alignr_epi8::<1>(os_hi, os);
            let oc = _mm512_and_si512(of, os_s1);
            let op_active = !boundary_op_cont;
            let pm = _mm512_test_epi8_mask(oc, oc) & op_active;
            let tc = _mm512_test_epi8_mask(oc, op_triple_vec) & op_active;
            if (tc | (pm & (pm << 1))) != 0 {
                let third_is_triple_end =
                    _mm512_test_epi8_mask(os, _mm512_set1_epi8((OP_POLICY | OP_EQUAL) as i8));
                let maybe_triple = tc & ((third_is_triple_end >> 2) | (3u64 << 62));
                if (maybe_triple | (pm & (pm << 1))) != 0 {
                    *chunk_idx = cidx;
                    *token_count = tcnt;
                    *non_trivia_count = ncnt;
                    *previous_byte_class = restore_exit_prev_cls(
                        chunk_ptr,
                        cidx,
                        entry_cidx,
                        entry_prev_cls,
                        boundary_op_cont,
                    );
                    return CleanExit::CheckTriple;
                }
            }

            let op_cont = (pm << 1) | boundary_op_cont;
            let same_run = (ws & ((ws << 1) | prev_ws)) | (id & ((id << 1) | prev_id));
            let starts_mask = !(same_run | op_cont);

            // `0b`/`0B`/`0o`/`0O` always has a following `CLS_IDENT` byte, so gating with
            // `(id >> 1) | (1 << 63)` skips ~99% of standalone `0` literals (`0,`, `0)`, `0;`).
            if fa != 0 {
                let zero_starts = starts_mask
                    & _mm512_cmpeq_epi8_mask(chunk_vec, zero_char_vec)
                    & ((id >> 1) | (1u64 << 63));
                if zero_starts != 0 {
                    let lower = _mm512_or_si512(chunk_vec, case_bit_vec);
                    let bo = _mm512_cmpeq_epi8_mask(lower, b_char_vec)
                        | _mm512_cmpeq_epi8_mask(lower, o_char_vec);
                    if (zero_starts & ((bo >> 1) | (1u64 << 63))) != 0 {
                        *chunk_idx = cidx;
                        *token_count = tcnt;
                        *non_trivia_count = ncnt;
                        *previous_byte_class = restore_exit_prev_cls(
                            chunk_ptr,
                            cidx,
                            entry_cidx,
                            entry_prev_cls,
                            boundary_op_cont,
                        );
                        return CleanExit::CheckRadix;
                    }
                }
            }

            *out_ptr.add(cidx) = starts_mask;
            tcnt += starts_mask.count_ones() as usize;
            if WITH_NON_TRIVIA {
                let nt = starts_mask & !ws;
                *non_trivia_ptr.add(cidx) = nt;
                ncnt += nt.count_ones() as usize;
            }
            cidx += 1;
            if next_special {
                let cont_cls = ((ws >> 63) as u8)
                    | (((id >> 62) as u8) & CLS_IDENT)
                    | (((fa >> 59) as u8) & CLS_FLOAT_ADJ);
                prev_cls = if ((starts_mask & mc) as i64) < 0 {
                    *ASCII_CLASS_256.get_unchecked(*chunk_ptr.add(63) as usize)
                } else {
                    cont_cls
                };
                *chunk_idx = cidx;
                *token_count = tcnt;
                *non_trivia_count = ncnt;
                *previous_byte_class = prev_cls;
                return CleanExit::Special;
            }

            prev_ws = ws >> 63;
            prev_id = id >> 63;
            prev_fa = fa >> 63;
            prev_fp = fp >> 63;
            boundary_op_cont = pm >> 63;
            chunk_ptr = next_ptr;
            chunk_vec = b_next;
            code = code_next;
            of = of_next;
            os = os_next;
        }

        // Final chunk (`cidx == full_chunks - 1`): no `next` chunk to load.
        let fa = _mm512_cmpeq_epi8_mask(code, fa_vec);
        let ws = _mm512_cmpeq_epi8_mask(code, ws_vec);
        let id = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec);
        let fp = _mm512_cmplt_epu8_mask(code, four_vec);
        let mc = !_mm512_movepi8_mask(code);
        let float_cand = (fp & ((fa << 1) | prev_fa))
            | (fa & ((fp << 1) | prev_fp))
            | (fp & (id << 1) & ((fa << 2) | (prev_fa << 1)))
            | (fp & prev_id);
        prev_cls = restore_exit_prev_cls(
            chunk_ptr,
            cidx,
            entry_cidx,
            entry_prev_cls,
            boundary_op_cont,
        );
        if float_cand != 0 {
            exit = CleanExit::CheckFloat;
        } else {
            let os_hi = std::arch::x86_64::_mm512_alignr_epi64::<2>(zero, os);
            let os_s1 = std::arch::x86_64::_mm512_alignr_epi8::<1>(os_hi, os);
            let oc = _mm512_and_si512(of, os_s1);
            let op_active = !boundary_op_cont;
            let pm = _mm512_test_epi8_mask(oc, oc) & op_active;
            let tc = _mm512_test_epi8_mask(oc, op_triple_vec) & op_active;
            if (tc | (pm & (pm << 1))) != 0 {
                exit = CleanExit::CheckTriple;
            } else {
                let op_cont = (pm << 1) | boundary_op_cont;
                let same_run = (ws & ((ws << 1) | prev_ws)) | (id & ((id << 1) | prev_id));
                let starts_mask = !(same_run | op_cont);
                let mut radix_exit = false;
                if fa != 0 {
                    let zero_starts =
                        starts_mask & _mm512_cmpeq_epi8_mask(chunk_vec, zero_char_vec);
                    if zero_starts != 0 {
                        let lower = _mm512_or_si512(chunk_vec, case_bit_vec);
                        let bo = _mm512_cmpeq_epi8_mask(lower, b_char_vec)
                            | _mm512_cmpeq_epi8_mask(lower, o_char_vec);
                        if (zero_starts & ((bo >> 1) | (1u64 << 63))) != 0 {
                            exit = CleanExit::CheckRadix;
                            radix_exit = true;
                        }
                    }
                }
                if !radix_exit {
                    *out_ptr.add(cidx) = starts_mask;
                    tcnt += starts_mask.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        let nt = starts_mask & !ws;
                        *non_trivia_ptr.add(cidx) = nt;
                        ncnt += nt.count_ones() as usize;
                    }
                    let cont_cls = ((ws >> 63) as u8)
                        | (((id >> 62) as u8) & CLS_IDENT)
                        | (((fa >> 59) as u8) & CLS_FLOAT_ADJ);
                    prev_cls = if ((starts_mask & mc) as i64) < 0 {
                        *ASCII_CLASS_256.get_unchecked(*chunk_ptr.add(63) as usize)
                    } else {
                        cont_cls
                    };
                    cidx += 1;
                }
            }
        }

        *chunk_idx = cidx;
        *token_count = tcnt;
        *non_trivia_count = ncnt;
        *previous_byte_class = prev_cls;
        exit
    }
}

/// Resolves one clean 64-byte chunk that flagged `CheckFloat`, `CheckTriple`, or `CheckRadix`
/// outside the call-free hot loop (single classification, no redundant `has_real_float_boundary` load).
/// Returns `Ok(true)` to continue scanning, `Ok(false)` to bail to the scalar masked bridge,
/// or `Err(())` on a split radix literal.
#[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
#[inline(never)]
unsafe fn resolve_clean_edge_avx512<const WITH_NON_TRIVIA: bool>(
    source: &str,
    bytes_ptr: *const u8,
    source_len: usize,
    chunk_idx: usize,
    out_ptr: *mut u64,
    non_trivia_ptr: *mut u64,
    token_count: &mut usize,
    non_trivia_count: &mut usize,
    previous_byte_class: &mut u8,
) -> Result<bool, ()> {
    unsafe {
        let chunk_start = chunk_idx * 64;
        let chunk_ptr = bytes_ptr.add(chunk_start);
        let chunk_vec = _mm512_loadu_si512(chunk_ptr.cast());
        let cls_lo = _mm512_loadu_si512(COMPACT_CLASS_LO.0.as_ptr().cast());
        let cls_hi = _mm512_loadu_si512(COMPACT_CLASS_HI.0.as_ptr().cast());
        let na = _mm512_movepi8_mask(chunk_vec);
        let code = _mm512_maskz_permutex2var_epi8(!na, cls_lo, chunk_vec, cls_hi);
        let zero = _mm512_setzero_si512();
        let ws_vec = _mm512_set1_epi8(COMPACT_WS as i8);
        let fa = _mm512_cmpeq_epi8_mask(code, _mm512_set1_epi8(COMPACT_FA as i8));
        let ws = _mm512_cmpeq_epi8_mask(code, ws_vec);
        let id = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec);
        let fp = _mm512_cmplt_epu8_mask(code, _mm512_set1_epi8(4));
        let mc = !_mm512_movepi8_mask(code);
        let zero_mask = _mm512_cmpeq_epi8_mask(chunk_vec, _mm512_set1_epi8(b'0' as i8));

        let prev_cls = *previous_byte_class;
        let mut boundary_op_cont = 0u64;
        if (prev_cls & (CLS_MM | CLS_COLON)) != 0 && (mc & 1) != 0 {
            let first_byte = *chunk_ptr;
            let prev_byte = *bytes_ptr.add(chunk_start - 1);
            let matched = *OP_FIRST_256.get_unchecked(prev_byte as usize)
                & *OP_SECOND_256.get_unchecked(first_byte as usize);
            if matched != 0 {
                if (matched & (OP_RANGE | OP_SHIFT)) != 0 {
                    return Ok(false);
                }
                boundary_op_cont = 1u64;
            }
        }

        let prev_ws = (prev_cls & CLS_WS) as u64;
        let prev_id = ((prev_cls & CLS_IDENT) >> 1) as u64;
        let prev_fa = ((prev_cls & CLS_FLOAT_ADJ) >> 4) as u64;
        let prev_fp = ((prev_cls & CLS_FLOAT_PUNCT) >> 6) as u64;
        let float_cand = (fp & ((fa << 1) | prev_fa))
            | (fa & ((fp << 1) | prev_fp))
            | (fp & (id << 1) & ((fa << 2) | (prev_fa << 1)))
            | (fp & prev_id);
        if float_cand != 0
            && has_real_float_boundary_avx512_compact(
                bytes_ptr,
                source_len,
                chunk_start,
                u64::MAX,
                chunk_vec,
                id,
                fa,
                fp,
                prev_cls,
            )
        {
            return Ok(false);
        }

        let op_first_64 = _mm512_loadu_si512(COMPACT_OP_FIRST_64.0.as_ptr().cast());
        let op_second_64 = _mm512_loadu_si512(COMPACT_OP_SECOND_64.0.as_ptr().cast());
        let of = std::arch::x86_64::_mm512_shuffle_epi8(op_first_64, code);
        let os = std::arch::x86_64::_mm512_shuffle_epi8(op_second_64, code);
        let os_hi = std::arch::x86_64::_mm512_alignr_epi64::<2>(zero, os);
        let os_s1 = std::arch::x86_64::_mm512_alignr_epi8::<1>(os_hi, os);
        let oc = _mm512_and_si512(of, os_s1);
        let op_active = !boundary_op_cont;
        let pair_mask = _mm512_test_epi8_mask(oc, oc) & op_active;
        let triple_candidates =
            _mm512_test_epi8_mask(oc, _mm512_set1_epi8((OP_RANGE | OP_SHIFT) as i8)) & op_active;
        let op_continuations = if (triple_candidates | (pair_mask & (pair_mask << 1))) == 0 {
            (pair_mask << 1) | boundary_op_cont
        } else {
            let Some(cont) = resolve_triple_op_scalar(
                bytes_ptr,
                source_len,
                chunk_start,
                pair_mask,
                triple_candidates,
                boundary_op_cont,
            ) else {
                return Ok(false);
            };
            cont
        };

        let same_run = (ws & ((ws << 1) | prev_ws)) | (id & ((id << 1) | prev_id));
        let starts_mask = !(same_run | op_continuations);
        let zero_starts = starts_mask & zero_mask;
        if zero_starts != 0
            && has_short_radix_prefix_scalar(bytes_ptr, source_len, chunk_start, zero_starts)
            && crate::bitmask_index::has_split_radix_in_chunk(source, chunk_start, starts_mask)
        {
            return Err(());
        }

        *out_ptr.add(chunk_idx) = starts_mask;
        *token_count += starts_mask.count_ones() as usize;
        if WITH_NON_TRIVIA {
            let nt = starts_mask & !ws;
            *non_trivia_ptr.add(chunk_idx) = nt;
            *non_trivia_count += nt.count_ones() as usize;
        }
        let cont_cls = ((ws >> 63) as u8)
            | (((id >> 62) as u8) & CLS_IDENT)
            | (((fa >> 59) as u8) & CLS_FLOAT_ADJ);
        *previous_byte_class = if ((starts_mask & mc) as i64) < 0 {
            *ASCII_CLASS_256.get_unchecked(*chunk_ptr.add(63) as usize)
        } else {
            cont_cls
        };
        Ok(true)
    }
}

/// Zen 4 / Ice Lake+ AVX-512 VBMI Stage-1 scanner.
/// Unified single-`vpermt2b` + dual-`vpshufb` compact classification shared across clean,
/// edge, `"..."` string (`pclmulqdq`), and `//` line-comment loops in one frame.
#[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,pclmulqdq,bmi2,bmi1,popcnt")]
pub(super) unsafe fn scan_run_avx512<const WITH_NON_TRIVIA: bool>(
    source: &str,
    full_chunks: usize,
    out_ptr: *mut u64,
    non_trivia_ptr: *mut u64,
    state: &mut FastScanState,
) -> bool {
    unsafe {
        let bytes = source.as_bytes();
        let bytes_ptr = bytes.as_ptr();
        let source_len = bytes.len();

        let cls_lo = _mm512_loadu_si512(COMPACT_CLASS_LO.0.as_ptr().cast());
        let cls_hi = _mm512_loadu_si512(COMPACT_CLASS_HI.0.as_ptr().cast());
        let op_first_64 = _mm512_loadu_si512(COMPACT_OP_FIRST_64.0.as_ptr().cast());
        let op_second_64 = _mm512_loadu_si512(COMPACT_OP_SECOND_64.0.as_ptr().cast());

        let zero = _mm512_setzero_si512();
        let fa_vec = _mm512_set1_epi8(COMPACT_FA as i8);
        let ws_vec = _mm512_set1_epi8(COMPACT_WS as i8);
        let four_vec = _mm512_set1_epi8(4);
        let op_triple_vec = _mm512_set1_epi8((OP_RANGE | OP_SHIFT) as i8);
        let zero_char_vec = _mm512_set1_epi8(b'0' as i8);

        let mut chunk_idx = state.chunk_idx;
        let mut token_count = state.token_count;
        let mut non_trivia_count = state.non_trivia_count;
        let mut previous_byte_class = state.previous_byte_class;
        let mut prev_in_string = state.prev_in_string;
        let mut prev_escaped = state.prev_escaped;
        let mut open_string_start = state.open_string_start;
        let mut prev_in_line_comment = state.prev_in_line_comment;
        let mut prev_slash = state.prev_slash;

        'outer: while chunk_idx < full_chunks {
            if (prev_in_string | prev_in_line_comment | prev_slash) == 0 {
                loop {
                    let exit = scan_clean_run_avx512::<WITH_NON_TRIVIA>(
                        bytes_ptr,
                        full_chunks,
                        out_ptr,
                        non_trivia_ptr,
                        &mut chunk_idx,
                        &mut token_count,
                        &mut non_trivia_count,
                        &mut previous_byte_class,
                    );
                    if chunk_idx >= full_chunks {
                        break 'outer;
                    }
                    match exit {
                        CleanExit::Special => break,
                        CleanExit::Bail => break 'outer,
                        CleanExit::CheckFloat | CleanExit::CheckTriple | CleanExit::CheckRadix => {
                            match resolve_clean_edge_avx512::<WITH_NON_TRIVIA>(
                                source,
                                bytes_ptr,
                                source_len,
                                chunk_idx,
                                out_ptr,
                                non_trivia_ptr,
                                &mut token_count,
                                &mut non_trivia_count,
                                &mut previous_byte_class,
                            ) {
                                Ok(true) => {
                                    chunk_idx += 1;
                                    if chunk_idx >= full_chunks {
                                        break 'outer;
                                    }
                                }
                                Ok(false) => break 'outer,
                                Err(()) => return true,
                            }
                        }
                    }
                }
            }

            // Special loop: handles `//` line comments and `"..."` strings with hardware
            // `pclmulqdq` in the exact same AVX-512 frame; jumps directly back to the clean
            // inner loop via `continue 'outer` on the next clean chunk.
            while chunk_idx < full_chunks {
                let chunk_start = chunk_idx * 64;
                let chunk_ptr = bytes_ptr.add(chunk_start);
                let chunk_bytes = _mm512_loadu_si512(chunk_ptr.cast());
                let nl_mask = _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'\n' as i8));

                if prev_in_line_comment != 0 && nl_mask == 0 {
                    *out_ptr.add(chunk_idx) = 0;
                    if WITH_NON_TRIVIA {
                        *non_trivia_ptr.add(chunk_idx) = 0;
                    }
                    previous_byte_class = 0;
                    chunk_idx += 1;
                    continue;
                }

                let non_ascii_mask = _mm512_movepi8_mask(chunk_bytes);
                let code =
                    _mm512_maskz_permutex2var_epi8(!non_ascii_mask, cls_lo, chunk_bytes, cls_hi);

                if _mm512_cmpeq_epi8_mask(code, zero) == 0
                    && (prev_in_string | prev_in_line_comment | prev_slash) == 0
                {
                    continue 'outer;
                }

                if _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'#' as i8)) != 0 {
                    break 'outer;
                }

                let quote_mask = _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'"' as i8));
                let slash_mask = _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'/' as i8));

                // Sub-path A: Pure `"..."` string chunk via hardware `pclmulqdq`.
                if slash_mask == 0 && (prev_in_line_comment | prev_slash) == 0 {
                    let bs_mask =
                        _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'\\' as i8));
                    let mut next_prev_escaped = prev_escaped;
                    let escaped = if (bs_mask | prev_escaped) != 0 {
                        find_escaped(bs_mask, &mut next_prev_escaped)
                    } else {
                        0
                    };
                    let unescaped_quotes = quote_mask & !escaped;
                    let in_string = prefix_xor_pclmul(unescaped_quotes) ^ prev_in_string;
                    let string_interior = in_string | unescaped_quotes;
                    let string_starts = unescaped_quotes & in_string;

                    if ((bs_mask & in_string) != 0)
                        || prev_escaped != 0
                        || ((bs_mask & !in_string & (quote_mask >> 1)) != 0)
                    {
                        break 'outer;
                    }

                    let nl_cr_mask = nl_mask
                        | _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'\r' as i8));
                    if (in_string & nl_cr_mask) != 0 {
                        break 'outer;
                    }

                    let invalid_mask = _mm512_cmpeq_epi8_mask(code, zero);
                    if (invalid_mask & !string_interior) != 0 {
                        break 'outer;
                    }

                    let active = !string_interior;
                    if active == 0 {
                        if (in_string as i64) < 0 && string_starts != 0 {
                            open_string_start =
                                chunk_start + (63 - string_starts.leading_zeros() as usize);
                        }
                        prev_in_string = ((in_string as i64) >> 63) as u64;
                        prev_escaped = next_prev_escaped;
                        previous_byte_class = 0;
                        *out_ptr.add(chunk_idx) = string_starts;
                        token_count += string_starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_ptr.add(chunk_idx) = string_starts;
                            non_trivia_count += string_starts.count_ones() as usize;
                        }
                        chunk_idx += 1;
                        continue;
                    }

                    let ws_raw = _mm512_cmpeq_epi8_mask(code, ws_vec);
                    let id_raw = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec);
                    let prev_id_raw = ((previous_byte_class & CLS_IDENT) >> 1) as u64;
                    if (string_starts & (((id_raw & active) << 1) | prev_id_raw)) != 0 {
                        break 'outer;
                    }
                    let ws = ws_raw & active;
                    let id = id_raw & active;
                    if (active & 1) != 0 {
                        let first_cls = *ASCII_CLASS_256.get_unchecked(*chunk_ptr as usize);
                        if ((previous_byte_class & CLS_MM) != 0
                            && (first_cls & (CLS_MM | CLS_IDENT)) != 0)
                            || (previous_byte_class & first_cls & CLS_COLON) != 0
                            || ((previous_byte_class & CLS_IDENT) != 0
                                && (first_cls & CLS_FLOAT_PUNCT) != 0)
                        {
                            break 'outer;
                        }
                    }
                    let prev_ws = (previous_byte_class & CLS_WS) as u64;
                    let ws_starts = ws & !((ws << 1) | prev_ws);
                    let id_starts = id & !((id << 1) | prev_id_raw);

                    let Some(continuations) = operator_continuations_compact_avx512(
                        code,
                        active,
                        bytes,
                        chunk_start,
                        op_first_64,
                        op_second_64,
                        zero,
                        op_triple_vec,
                    ) else {
                        break 'outer;
                    };
                    let starts = ((ws_starts | id_starts | !(ws | id)) & active & !continuations)
                        | string_starts;

                    let float_adj_mask = _mm512_cmpeq_epi8_mask(code, fa_vec) & active;
                    let float_punct_mask = _mm512_cmplt_epu8_mask(code, four_vec) & active;
                    let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
                    let prev_float_punct = ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
                    let prev_ident_active =
                        (((previous_byte_class & CLS_IDENT) >> 1) as u64) & active;
                    let float_cand = (float_punct_mask & ((float_adj_mask << 1) | prev_float_adj))
                        | (float_adj_mask & ((float_punct_mask << 1) | prev_float_punct))
                        | (float_punct_mask
                            & (id << 1)
                            & ((float_adj_mask << 2) | (prev_float_adj << 1)))
                        | (float_punct_mask & prev_ident_active);
                    if float_cand != 0
                        && has_real_float_boundary_avx512_cold(
                            bytes_ptr,
                            source_len,
                            chunk_start,
                            active,
                            float_adj_mask,
                            float_punct_mask,
                            previous_byte_class,
                        )
                    {
                        break 'outer;
                    }

                    if (in_string as i64) < 0 && string_starts != 0 {
                        open_string_start =
                            chunk_start + (63 - string_starts.leading_zeros() as usize);
                    }
                    prev_in_string = ((in_string as i64) >> 63) as u64;
                    prev_escaped = next_prev_escaped;
                    let last_class = *ASCII_CLASS_256.get_unchecked(*chunk_ptr.add(63) as usize);
                    previous_byte_class = if (active as i64) >= 0 {
                        0
                    } else if (starts as i64) < 0 {
                        last_class
                    } else {
                        last_class & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
                    };

                    let zero_starts =
                        starts & active & _mm512_cmpeq_epi8_mask(chunk_bytes, zero_char_vec);
                    if zero_starts != 0
                        && has_short_radix_prefix_scalar(
                            bytes_ptr,
                            source_len,
                            chunk_start,
                            zero_starts,
                        )
                        && crate::bitmask_index::has_split_radix_in_chunk(
                            source,
                            chunk_start,
                            starts,
                        )
                    {
                        return true;
                    }

                    *out_ptr.add(chunk_idx) = starts;
                    token_count += starts.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        let non_trivia_mask = starts & !ws;
                        *non_trivia_ptr.add(chunk_idx) = non_trivia_mask;
                        non_trivia_count += non_trivia_mask.count_ones() as usize;
                    }
                    chunk_idx += 1;
                    continue;
                }

                // Sub-path B: Pure `// ... \n` line-comment / `/` chunk (no `"` and not in a string).
                if quote_mask == 0 && prev_in_string == 0 {
                    let mut in_lc = prev_in_line_comment;
                    let mut in_comment = 0u64;
                    let mut comment_starts = 0u64;
                    let mut next_prev_slash = 0u64;
                    let mut bail = false;

                    if prev_slash != 0 {
                        if (slash_mask & 1) != 0 {
                            in_lc = u64::MAX;
                        } else if matches!(*chunk_ptr, b'*' | b'%' | b'|' | b'!' | b'=') {
                            bail = true;
                        }
                    }

                    if !bail {
                        if in_lc != 0 {
                            if nl_mask == 0 {
                                in_comment = u64::MAX;
                            } else {
                                in_comment = nl_mask.isolate_lowest_one().wrapping_sub(1);
                                in_lc = 0;
                            }
                        }

                        let mut rem_slash = slash_mask & !in_comment;
                        while rem_slash != 0 {
                            let slash_offset = rem_slash.trailing_zeros() as usize;
                            if slash_offset < 63 && ((slash_mask >> (slash_offset + 1)) & 1) != 0 {
                                comment_starts |= 1u64 << slash_offset;
                                let after_nl = nl_mask & (u64::MAX << (slash_offset + 1));
                                if after_nl == 0 {
                                    in_comment |= u64::MAX << slash_offset;
                                    in_lc = u64::MAX;
                                    break;
                                } else {
                                    let end = after_nl.trailing_zeros() as usize;
                                    in_comment |= ((1u64 << end) - 1) & (u64::MAX << slash_offset);
                                    rem_slash &= u64::MAX << end;
                                }
                            } else if slash_offset == 63 {
                                if WITH_NON_TRIVIA
                                    && !(chunk_start + 64 < source_len
                                        && matches!(*chunk_ptr.add(64), b'/' | b'*'))
                                {
                                    bail = true;
                                    break;
                                }
                                comment_starts |= 1u64 << 63;
                                in_comment |= 1u64 << 63;
                                next_prev_slash = 1;
                                break;
                            } else {
                                let next_byte = *chunk_ptr.add(slash_offset + 1);
                                if next_byte == b'*' {
                                    bail = true;
                                    break;
                                }
                                rem_slash &= rem_slash - 1;
                            }
                        }
                    }

                    if bail {
                        break 'outer;
                    }

                    let invalid_mask = _mm512_cmpeq_epi8_mask(code, zero);
                    if (invalid_mask & !in_comment) != 0 {
                        break 'outer;
                    }

                    let active = !in_comment;
                    if active == 0 {
                        prev_in_line_comment = in_lc;
                        prev_slash = next_prev_slash;
                        previous_byte_class = 0;
                        *out_ptr.add(chunk_idx) = comment_starts;
                        token_count += comment_starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_ptr.add(chunk_idx) = 0;
                        }
                        chunk_idx += 1;
                        continue;
                    }

                    let ws = _mm512_cmpeq_epi8_mask(code, ws_vec) & active;
                    // Fast path for full-line comments (`    // ...\n`): active bytes are only
                    // leading/trailing whitespace — skip operator, float, and radix checks!
                    if ws == active {
                        let prev_ws = (previous_byte_class & CLS_WS) as u64;
                        let starts = (ws & !((ws << 1) | prev_ws)) | comment_starts;
                        prev_in_line_comment = in_lc;
                        prev_slash = next_prev_slash;
                        previous_byte_class = if (active as i64) < 0 { CLS_WS } else { 0 };
                        *out_ptr.add(chunk_idx) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_ptr.add(chunk_idx) = 0;
                        }
                        chunk_idx += 1;
                        continue;
                    }

                    let id = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec) & active;
                    if (active & 1) != 0 {
                        let first_cls = *ASCII_CLASS_256.get_unchecked(*chunk_ptr as usize);
                        if ((previous_byte_class & CLS_MM) != 0
                            && (first_cls & (CLS_MM | CLS_IDENT)) != 0)
                            || (previous_byte_class & first_cls & CLS_COLON) != 0
                            || ((previous_byte_class & CLS_IDENT) != 0
                                && (first_cls & CLS_FLOAT_PUNCT) != 0)
                        {
                            break 'outer;
                        }
                    }
                    let prev_ws = (previous_byte_class & CLS_WS) as u64;
                    let prev_id = ((previous_byte_class & CLS_IDENT) >> 1) as u64;
                    let ws_starts = ws & !((ws << 1) | prev_ws);
                    let id_starts = id & !((id << 1) | prev_id);

                    let Some(continuations) = operator_continuations_compact_avx512(
                        code,
                        active,
                        bytes,
                        chunk_start,
                        op_first_64,
                        op_second_64,
                        zero,
                        op_triple_vec,
                    ) else {
                        break 'outer;
                    };
                    let starts = ((ws_starts | id_starts | !(ws | id)) & active & !continuations)
                        | comment_starts;

                    let float_adj_mask = _mm512_cmpeq_epi8_mask(code, fa_vec) & active;
                    let float_punct_mask = _mm512_cmplt_epu8_mask(code, four_vec) & active;
                    let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
                    let prev_float_punct = ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
                    let prev_ident_active =
                        (((previous_byte_class & CLS_IDENT) >> 1) as u64) & active;
                    let float_cand = (float_punct_mask & ((float_adj_mask << 1) | prev_float_adj))
                        | (float_adj_mask & ((float_punct_mask << 1) | prev_float_punct))
                        | (float_punct_mask
                            & (id << 1)
                            & ((float_adj_mask << 2) | (prev_float_adj << 1)))
                        | (float_punct_mask & prev_ident_active);
                    if float_cand != 0
                        && has_real_float_boundary_avx512_cold(
                            bytes_ptr,
                            source_len,
                            chunk_start,
                            active,
                            float_adj_mask,
                            float_punct_mask,
                            previous_byte_class,
                        )
                    {
                        break 'outer;
                    }

                    prev_in_line_comment = in_lc;
                    prev_slash = next_prev_slash;
                    let last_class = *ASCII_CLASS_256.get_unchecked(*chunk_ptr.add(63) as usize);
                    previous_byte_class = if (active as i64) >= 0 {
                        0
                    } else if (starts as i64) < 0 {
                        last_class
                    } else {
                        last_class & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
                    };

                    let zero_starts =
                        starts & active & _mm512_cmpeq_epi8_mask(chunk_bytes, zero_char_vec);
                    if zero_starts != 0
                        && has_short_radix_prefix_scalar(
                            bytes_ptr,
                            source_len,
                            chunk_start,
                            zero_starts,
                        )
                        && crate::bitmask_index::has_split_radix_in_chunk(
                            source,
                            chunk_start,
                            starts,
                        )
                    {
                        return true;
                    }

                    *out_ptr.add(chunk_idx) = starts;
                    token_count += starts.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        let non_trivia_mask = starts & !(ws | comment_starts);
                        *non_trivia_ptr.add(chunk_idx) = non_trivia_mask;
                        non_trivia_count += non_trivia_mask.count_ones() as usize;
                    }
                    chunk_idx += 1;
                    continue;
                }

                break 'outer;
            }
        }

        state.chunk_idx = chunk_idx;
        state.token_count = token_count;
        state.non_trivia_count = non_trivia_count;
        state.previous_byte_class = previous_byte_class;
        state.prev_byte = if chunk_idx > 0 {
            *bytes_ptr.add(chunk_idx * 64 - 1)
        } else {
            0
        };
        state.prev_in_string = prev_in_string;
        state.prev_escaped = prev_escaped;
        state.open_string_start = open_string_start;
        state.prev_in_line_comment = prev_in_line_comment;
        state.prev_slash = prev_slash;
        false
    }
}

/// Fused AVX-512 VBMI2 + VBMI + BMI2 Stage 2a+2b pass: compacts `starts_masks` into `starts`
/// via register `vpcompressd` inside the same 64-byte chunk loop that packs `first_bytes` and
/// `second_bytes` into a ~2.5 KiB L1-resident tile, then flushes full 64-token ZMM vectors
/// while the tile's `starts` slice is still hot in L1d.
#[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,avx512vbmi2,bmi2,bmi1,popcnt")]
pub(in crate::simd) unsafe fn compact_and_fill_non_trivia_avx512_vbmi2(
    input: crate::simd::NonTriviaInput<'_>,
    starts: &mut Vec<u32>,
    ends: &mut Vec<u32>,
    kinds: &mut Vec<u8>,
    tables: crate::simd::FastKindTables<'_>,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    mut resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    let crate::simd::NonTriviaInput {
        bytes,
        starts_masks,
        non_trivia_masks,
        non_trivia_count,
    } = input;
    let crate::simd::FastKindTables {
        fast_kind_128,
        wide_fast_kind_128,
        first_prefix_mask_128,
        second_prefix_mask_128,
        fast_simd_kinds,
    } = tables;
    starts.clear();
    starts.reserve(non_trivia_count + 17);
    ends.clear();
    ends.reserve(non_trivia_count);
    kinds.clear();
    kinds.reserve(non_trivia_count + 64);
    let source_len = bytes.len();
    if non_trivia_count == 0 {
        starts.push(source_len as u32);
        return 0;
    }
    let mask_count = starts_masks.len();
    let safe_chunks = source_len.saturating_sub(8) / 64;
    if safe_chunks == 0 {
        unsafe {
            let written = compact_masks_raw_avx512(non_trivia_masks, 0, starts.as_mut_ptr());
            debug_assert_eq!(written, non_trivia_count);
            let starts_ptr = starts.as_ptr();
            let ends_ptr = ends.as_mut_ptr();
            let masks_ptr = starts_masks.as_ptr();
            for token_index in 0..written {
                *ends_ptr.add(token_index) = crate::simd::next_boundary_offset_unchecked(
                    masks_ptr,
                    mask_count,
                    *starts_ptr.add(token_index) as usize,
                    source_len,
                ) as u32;
            }
            ends.set_len(written);
            *starts.as_mut_ptr().add(written) = source_len as u32;
            starts.set_len(written + 1);
        }
        return 0;
    }
    debug_assert!(safe_chunks < mask_count);
    debug_assert_eq!(mask_count, non_trivia_masks.len());

    unsafe {
        let kind_lo = _mm512_loadu_si512(fast_kind_128.as_ptr().cast());
        let kind_hi = _mm512_loadu_si512(fast_kind_128.as_ptr().add(64).cast());
        let wide_kind_lo = _mm512_loadu_si512(wide_fast_kind_128.as_ptr().cast());
        let wide_kind_hi = _mm512_loadu_si512(wide_fast_kind_128.as_ptr().add(64).cast());
        let kw1_lo = _mm512_loadu_si512(first_prefix_mask_128.as_ptr().cast());
        let kw1_hi = _mm512_loadu_si512(first_prefix_mask_128.as_ptr().add(64).cast());
        let kw2_lo = _mm512_loadu_si512(second_prefix_mask_128.as_ptr().cast());
        let kw2_hi = _mm512_loadu_si512(second_prefix_mask_128.as_ptr().add(64).cast());

        let v_zero = _mm512_set1_epi8(b'0' as i8);
        let v_ten = _mm512_set1_epi8(10);
        let v_u = _mm512_set1_epi8(b'u' as i8);
        let v_i = _mm512_set1_epi8(b'i' as i8);
        let v_minus = _mm512_set1_epi8(b'-' as i8);
        let v_gt = _mm512_set1_epi8(b'>' as i8);
        let v_dot = _mm512_set1_epi8(b'.' as i8);
        let v_lt = _mm512_set1_epi8(b'<' as i8);
        let v_eq = _mm512_set1_epi8(b'=' as i8);

        let v_kind_dec_suffix = _mm512_set1_epi8(fast_simd_kinds.dec_int_suffix as i8);
        let v_kind_arrow = _mm512_set1_epi8(fast_simd_kinds.arrow as i8);
        let v_kind_dotdot = _mm512_set1_epi8(fast_simd_kinds.dot_dot as i8);
        let v_kind_lesseq = _mm512_set1_epi8(fast_simd_kinds.less_equal as i8);
        let identifier_kind = fast_simd_kinds.identifier;

        let step_16 = _mm512_set1_epi32(16);
        let step_64 = _mm512_set1_epi32(64);
        let mut offsets = _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);

        let bytes_ptr = bytes.as_ptr();
        let starts_masks_ptr = starts_masks.as_ptr();
        let nt_masks_ptr = non_trivia_masks.as_ptr();
        let starts_base = starts.as_mut_ptr();
        let mut starts_out = starts_base;
        let ends_base = ends.as_mut_ptr();
        let mut ends_out = ends_base;
        let kinds_ptr = kinds.as_mut_ptr();

        const TILE_FLUSH_THRESHOLD: usize = 960;
        let mut tile_first = [0u8; 1024 + 64];
        let mut tile_second = [0u8; 1024 + 64];
        let mut tile_wide_bits = [0u64; 18];
        let mut tile_w2_bits = [0u64; 18];
        let tile_first_ptr = tile_first.as_mut_ptr();
        let tile_second_ptr = tile_second.as_mut_ptr();
        let tile_wide_ptr = tile_wide_bits.as_mut_ptr();
        let tile_w2_ptr = tile_w2_bits.as_mut_ptr();

        let mut tile_tok_start = 0usize;
        let mut tile_len = 0usize;

        macro_rules! flush_tile_nt {
            () => {{
                let mut local = 0usize;
                let mut word_idx = 0usize;
                while local < tile_len {
                    let remaining = tile_len - local;
                    let valid_mask = if remaining >= 64 {
                        u64::MAX
                    } else {
                        (1u64 << remaining) - 1
                    };
                    let tok_base = tile_tok_start + local;
                    let first_bytes = _mm512_loadu_si512(tile_first_ptr.add(local).cast());
                    let second_bytes = _mm512_loadu_si512(tile_second_ptr.add(local).cast());
                    let wide_in_tokens = *tile_wide_ptr.add(word_idx) & valid_mask;
                    let width2_in_tokens = *tile_w2_ptr.add(word_idx) & valid_mask;

                    let base_kinds = _mm512_permutex2var_epi8(kind_lo, first_bytes, kind_hi);
                    let wide_kinds =
                        _mm512_permutex2var_epi8(wide_kind_lo, first_bytes, wide_kind_hi);

                    let digit_first =
                        _mm512_cmplt_epu8_mask(_mm512_sub_epi8(first_bytes, v_zero), v_ten);
                    let digit_second =
                        _mm512_cmplt_epu8_mask(_mm512_sub_epi8(second_bytes, v_zero), v_ten);
                    let ui_second = _mm512_cmpeq_epi8_mask(second_bytes, v_u)
                        | _mm512_cmpeq_epi8_mask(second_bytes, v_i);
                    let dec_suffix_fast = digit_first & ui_second & wide_in_tokens;
                    let dec_2d_fast = digit_first & digit_second & width2_in_tokens;

                    let arrow_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_minus)
                        & _mm512_cmpeq_epi8_mask(second_bytes, v_gt)
                        & width2_in_tokens;
                    let dotdot_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_dot)
                        & _mm512_cmpeq_epi8_mask(second_bytes, v_dot)
                        & width2_in_tokens;
                    let lesseq_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_lt)
                        & _mm512_cmpeq_epi8_mask(second_bytes, v_eq)
                        & width2_in_tokens;

                    let mut merged_kinds = _mm512_mask_blend_epi8(
                        wide_in_tokens & !dec_2d_fast,
                        base_kinds,
                        wide_kinds,
                    );
                    merged_kinds =
                        _mm512_mask_mov_epi8(merged_kinds, dec_suffix_fast, v_kind_dec_suffix);
                    merged_kinds = _mm512_mask_mov_epi8(merged_kinds, arrow_fast, v_kind_arrow);
                    merged_kinds = _mm512_mask_mov_epi8(merged_kinds, dotdot_fast, v_kind_dotdot);
                    merged_kinds = _mm512_mask_mov_epi8(merged_kinds, lesseq_fast, v_kind_lesseq);
                    _mm512_storeu_si512(kinds_ptr.add(tok_base).cast(), merged_kinds);

                    let kw1 = _mm512_permutex2var_epi8(kw1_lo, first_bytes, kw1_hi);
                    let kw2 = _mm512_permutex2var_epi8(kw2_lo, second_bytes, kw2_hi);
                    let mut prefix_fixup =
                        (_mm512_test_epi8_mask(kw1, kw2) & wide_in_tokens) & !arrow_fast;
                    while prefix_fixup != 0 {
                        let i0 = prefix_fixup.trailing_zeros() as usize;
                        let remaining_fixup = prefix_fixup & (prefix_fixup - 1);
                        if remaining_fixup != 0 {
                            let i1 = remaining_fixup.trailing_zeros() as usize;
                            prefix_fixup = remaining_fixup & (remaining_fixup - 1);
                            let t0 = tok_base + i0;
                            let t1 = tok_base + i1;
                            let s0 = *starts_base.add(t0) as usize;
                            let e0 = *ends_base.add(t0) as usize;
                            let s1 = *starts_base.add(t1) as usize;
                            let e1 = *ends_base.add(t1) as usize;
                            let w0 =
                                std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>()).to_le();
                            let w1 =
                                std::ptr::read_unaligned(bytes_ptr.add(s1).cast::<u64>()).to_le();
                            *kinds_ptr.add(t0) = resolve_fast(w0, s0, e0 - s0, identifier_kind);
                            *kinds_ptr.add(t1) = resolve_fast(w1, s1, e1 - s1, identifier_kind);
                        } else {
                            prefix_fixup = 0;
                            let t0 = tok_base + i0;
                            let s0 = *starts_base.add(t0) as usize;
                            let e0 = *ends_base.add(t0) as usize;
                            let w0 =
                                std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>()).to_le();
                            *kinds_ptr.add(t0) = resolve_fast(w0, s0, e0 - s0, identifier_kind);
                        }
                    }

                    let special_handled = dec_suffix_fast | dec_2d_fast | dotdot_fast | lesseq_fast;
                    let mut special_fixup =
                        (_mm512_movepi8_mask(wide_kinds) & wide_in_tokens) & !special_handled;
                    while special_fixup != 0 {
                        let local_idx = special_fixup.trailing_zeros() as usize;
                        special_fixup &= special_fixup - 1;
                        let tok_idx = tok_base + local_idx;
                        let token_start = *starts_base.add(tok_idx) as usize;
                        let token_end = *ends_base.add(tok_idx) as usize;
                        let first = *bytes_ptr.add(token_start);
                        *kinds_ptr.add(tok_idx) =
                            resolve_special(tok_idx, token_start, token_end, first);
                    }

                    local += 64;
                    word_idx += 1;
                }
                tile_tok_start += tile_len;
            }};
        }

        for chunk_idx in 0..safe_chunks {
            let nt_mask = *nt_masks_ptr.add(chunk_idx);
            if nt_mask == 0 {
                offsets = _mm512_add_epi32(offsets, step_64);
                continue;
            }

            let prev_out = starts_out;
            let m0 = nt_mask as u16;
            let c0 = _mm512_maskz_compress_epi32(m0, offsets);
            _mm512_storeu_si512(starts_out.cast(), c0);
            starts_out = starts_out.add(m0.count_ones() as usize);

            let o1 = _mm512_add_epi32(offsets, step_16);
            let m1 = (nt_mask >> 16) as u16;
            let c1 = _mm512_maskz_compress_epi32(m1, o1);
            _mm512_storeu_si512(starts_out.cast(), c1);
            starts_out = starts_out.add(m1.count_ones() as usize);

            let o2 = _mm512_add_epi32(o1, step_16);
            let m2 = (nt_mask >> 32) as u16;
            let c2 = _mm512_maskz_compress_epi32(m2, o2);
            _mm512_storeu_si512(starts_out.cast(), c2);
            starts_out = starts_out.add(m2.count_ones() as usize);

            let o3 = _mm512_add_epi32(o2, step_16);
            let m3 = (nt_mask >> 48) as u16;
            let c3 = _mm512_maskz_compress_epi32(m3, o3);
            _mm512_storeu_si512(starts_out.cast(), c3);
            starts_out = starts_out.add(m3.count_ones() as usize);

            offsets = _mm512_add_epi32(o3, step_16);
            let count = starts_out.offset_from(prev_out) as usize;

            // Populate exact exclusive ends right from `s_mask` in registers (same cache line
            // for >94% of tokens; spills to next chunk only on the last token crossing byte 63).
            let s_mask = *starts_masks_ptr.add(chunk_idx);
            let chunk_base = chunk_idx * 64;
            let mut nt_rem = nt_mask;
            while nt_rem != 0 {
                let bit = nt_rem.trailing_zeros() as usize;
                nt_rem &= nt_rem - 1;
                let after = (s_mask >> bit) >> 1;
                let end = if after != 0 {
                    chunk_base + bit + 1 + after.trailing_zeros() as usize
                } else {
                    crate::simd::next_boundary_offset_unchecked(
                        starts_masks_ptr,
                        mask_count,
                        chunk_base + bit,
                        source_len,
                    )
                };
                *ends_out = end as u32;
                ends_out = ends_out.add(1);
            }

            if tile_len >= TILE_FLUSH_THRESHOLD {
                flush_tile_nt!();
                tile_len = 0;
                *tile_wide_ptr = 0;
                *tile_w2_ptr = 0;
            }

            let chunk_ptr = bytes_ptr.add(chunk_base);
            let chunk_bytes = _mm512_loadu_si512(chunk_ptr.cast());
            let chunk_bytes_1 = _mm512_loadu_si512(chunk_ptr.add(1).cast());
            let first_bytes = _mm512_maskz_compress_epi8(nt_mask, chunk_bytes);
            let second_bytes = _mm512_maskz_compress_epi8(nt_mask, chunk_bytes_1);
            _mm512_storeu_si512(tile_first_ptr.add(tile_len).cast(), first_bytes);
            _mm512_storeu_si512(tile_second_ptr.add(tile_len).cast(), second_bytes);

            let next_s_mask = *starts_masks_ptr.add(chunk_idx + 1);
            let sm1 = (s_mask >> 1) | ((next_s_mask & 1) << 63);
            let sm2 = (s_mask >> 2) | ((next_s_mask & 3) << 62);
            let wide_in_chunk = nt_mask & !sm1;
            let width2_in_chunk = wide_in_chunk & sm2;
            let wide_in_tokens = _pext_u64(wide_in_chunk, nt_mask);
            let width2_in_tokens = _pext_u64(width2_in_chunk, nt_mask);

            let word_idx = tile_len >> 6;
            let bit_off = tile_len & 63;
            *tile_wide_ptr.add(word_idx) |= wide_in_tokens << bit_off;
            *tile_wide_ptr.add(word_idx + 1) = (wide_in_tokens >> 1) >> (63 - bit_off);
            *tile_w2_ptr.add(word_idx) |= width2_in_tokens << bit_off;
            *tile_w2_ptr.add(word_idx + 1) = (width2_in_tokens >> 1) >> (63 - bit_off);

            tile_len += count;
        }

        let tail_written = compact_masks_raw_avx512(
            &non_trivia_masks[safe_chunks..],
            (safe_chunks * 64) as u32,
            starts_out,
        );
        for tail_index in 0..tail_written {
            let token_start = *starts_out.add(tail_index) as usize;
            *ends_out = crate::simd::next_boundary_offset_unchecked(
                starts_masks_ptr,
                mask_count,
                token_start,
                source_len,
            ) as u32;
            ends_out = ends_out.add(1);
        }
        let total_written = starts_out.offset_from(starts_base) as usize + tail_written;
        debug_assert_eq!(total_written, non_trivia_count);
        *starts_base.add(total_written) = source_len as u32;
        starts.set_len(total_written + 1);
        ends.set_len(total_written);

        if tile_len > 0 {
            flush_tile_nt!();
        }

        kinds.set_len(tile_tok_start);
        tile_tok_start
    }
}

#[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,avx512vbmi2,bmi2,bmi1,popcnt")]
pub(in crate::simd) unsafe fn compact_and_fill_kinds_avx512_vbmi2(
    input: crate::simd::BitmaskInput<'_>,
    starts: &mut Vec<u32>,
    kinds: &mut Vec<u8>,
    tables: crate::simd::FastKindTables<'_>,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    mut resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    let crate::simd::BitmaskInput {
        bytes,
        starts_masks,
        token_count,
    } = input;
    let crate::simd::FastKindTables {
        fast_kind_128,
        wide_fast_kind_128,
        first_prefix_mask_128,
        second_prefix_mask_128,
        fast_simd_kinds,
    } = tables;
    starts.clear();
    starts.reserve(token_count + 17);
    kinds.clear();
    // Reserve 64 slack bytes so `_mm512_storeu_si512` at `tok_base < token_count` never overruns.
    kinds.reserve(token_count + 64);
    let source_len = bytes.len();
    if token_count == 0 {
        starts.push(source_len as u32);
        return 0;
    }
    let safe_chunks = source_len.saturating_sub(8) / 64;
    if safe_chunks == 0 {
        unsafe {
            let written = compact_masks_raw_avx512(starts_masks, 0, starts.as_mut_ptr());
            debug_assert_eq!(written, token_count);
            *starts.as_mut_ptr().add(written) = source_len as u32;
            starts.set_len(written + 1);
        }
        return 0;
    }
    debug_assert!(safe_chunks < starts_masks.len());

    unsafe {
        let kind_lo = _mm512_loadu_si512(fast_kind_128.as_ptr().cast());
        let kind_hi = _mm512_loadu_si512(fast_kind_128.as_ptr().add(64).cast());
        let wide_kind_lo = _mm512_loadu_si512(wide_fast_kind_128.as_ptr().cast());
        let wide_kind_hi = _mm512_loadu_si512(wide_fast_kind_128.as_ptr().add(64).cast());
        let kw1_lo = _mm512_loadu_si512(first_prefix_mask_128.as_ptr().cast());
        let kw1_hi = _mm512_loadu_si512(first_prefix_mask_128.as_ptr().add(64).cast());
        let kw2_lo = _mm512_loadu_si512(second_prefix_mask_128.as_ptr().cast());
        let kw2_hi = _mm512_loadu_si512(second_prefix_mask_128.as_ptr().add(64).cast());

        let v_zero = _mm512_set1_epi8(b'0' as i8);
        let v_ten = _mm512_set1_epi8(10);
        let v_u = _mm512_set1_epi8(b'u' as i8);
        let v_i = _mm512_set1_epi8(b'i' as i8);
        let v_minus = _mm512_set1_epi8(b'-' as i8);
        let v_gt = _mm512_set1_epi8(b'>' as i8);
        let v_dot = _mm512_set1_epi8(b'.' as i8);
        let v_lt = _mm512_set1_epi8(b'<' as i8);
        let v_eq = _mm512_set1_epi8(b'=' as i8);
        let v_slash = _mm512_set1_epi8(b'/' as i8);

        let v_kind_dec_suffix = _mm512_set1_epi8(fast_simd_kinds.dec_int_suffix as i8);
        let v_kind_arrow = _mm512_set1_epi8(fast_simd_kinds.arrow as i8);
        let v_kind_dotdot = _mm512_set1_epi8(fast_simd_kinds.dot_dot as i8);
        let v_kind_lesseq = _mm512_set1_epi8(fast_simd_kinds.less_equal as i8);
        let v_kind_comment_line = _mm512_set1_epi8(fast_simd_kinds.comment_line as i8);
        let identifier_kind = fast_simd_kinds.identifier;

        let step_16 = _mm512_set1_epi32(16);
        let step_64 = _mm512_set1_epi32(64);
        let mut offsets = _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);

        let bytes_ptr = bytes.as_ptr();
        let masks_ptr = starts_masks.as_ptr();
        let starts_base = starts.as_mut_ptr();
        let mut starts_out = starts_base;
        let kinds_ptr = kinds.as_mut_ptr();

        // L1-resident tile buffers (~2.5 KiB total): packs ~14-token 64-byte chunks into
        // full 64-token ZMM vectors (`4.5x` fewer `vpermi2b` / SIMD classifier iterations)
        // while keeping the tile's `starts` slice hot in L1d.
        const TILE_FLUSH_THRESHOLD: usize = 960;
        let mut tile_first = [0u8; 1024 + 64];
        let mut tile_second = [0u8; 1024 + 64];
        let mut tile_wide_bits = [0u64; 18];
        let mut tile_w2_bits = [0u64; 18];
        let tile_first_ptr = tile_first.as_mut_ptr();
        let tile_second_ptr = tile_second.as_mut_ptr();
        let tile_wide_ptr = tile_wide_bits.as_mut_ptr();
        let tile_w2_ptr = tile_w2_bits.as_mut_ptr();

        let mut tile_tok_start = 0usize;
        let mut tile_len = 0usize;

        macro_rules! flush_tile {
            () => {{
                let mut local = 0usize;
                let mut word_idx = 0usize;
                while local < tile_len {
                    let remaining = tile_len - local;
                    let valid_mask = if remaining >= 64 {
                        u64::MAX
                    } else {
                        (1u64 << remaining) - 1
                    };
                    let tok_base = tile_tok_start + local;
                    let first_bytes = _mm512_loadu_si512(tile_first_ptr.add(local).cast());
                    let second_bytes = _mm512_loadu_si512(tile_second_ptr.add(local).cast());
                    let wide_in_tokens = *tile_wide_ptr.add(word_idx) & valid_mask;
                    let width2_in_tokens = *tile_w2_ptr.add(word_idx) & valid_mask;

                    let base_kinds = _mm512_permutex2var_epi8(kind_lo, first_bytes, kind_hi);
                    let wide_kinds =
                        _mm512_permutex2var_epi8(wide_kind_lo, first_bytes, wide_kind_hi);

                    let digit_first =
                        _mm512_cmplt_epu8_mask(_mm512_sub_epi8(first_bytes, v_zero), v_ten);
                    let digit_second =
                        _mm512_cmplt_epu8_mask(_mm512_sub_epi8(second_bytes, v_zero), v_ten);
                    let ui_second = _mm512_cmpeq_epi8_mask(second_bytes, v_u)
                        | _mm512_cmpeq_epi8_mask(second_bytes, v_i);
                    let dec_suffix_fast = digit_first & ui_second & wide_in_tokens;
                    let dec_2d_fast = digit_first & digit_second & width2_in_tokens;

                    let arrow_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_minus)
                        & _mm512_cmpeq_epi8_mask(second_bytes, v_gt)
                        & width2_in_tokens;
                    let dotdot_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_dot)
                        & _mm512_cmpeq_epi8_mask(second_bytes, v_dot)
                        & width2_in_tokens;
                    let lesseq_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_lt)
                        & _mm512_cmpeq_epi8_mask(second_bytes, v_eq)
                        & width2_in_tokens;
                    let line_comment_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_slash)
                        & _mm512_cmpeq_epi8_mask(second_bytes, v_slash)
                        & wide_in_tokens;

                    let mut merged_kinds = _mm512_mask_blend_epi8(
                        wide_in_tokens & !dec_2d_fast,
                        base_kinds,
                        wide_kinds,
                    );
                    merged_kinds =
                        _mm512_mask_mov_epi8(merged_kinds, dec_suffix_fast, v_kind_dec_suffix);
                    merged_kinds = _mm512_mask_mov_epi8(merged_kinds, arrow_fast, v_kind_arrow);
                    merged_kinds = _mm512_mask_mov_epi8(merged_kinds, dotdot_fast, v_kind_dotdot);
                    merged_kinds = _mm512_mask_mov_epi8(merged_kinds, lesseq_fast, v_kind_lesseq);
                    merged_kinds =
                        _mm512_mask_mov_epi8(merged_kinds, line_comment_fast, v_kind_comment_line);
                    _mm512_storeu_si512(kinds_ptr.add(tok_base).cast(), merged_kinds);

                    let kw1 = _mm512_permutex2var_epi8(kw1_lo, first_bytes, kw1_hi);
                    let kw2 = _mm512_permutex2var_epi8(kw2_lo, second_bytes, kw2_hi);
                    let mut prefix_fixup =
                        (_mm512_test_epi8_mask(kw1, kw2) & wide_in_tokens) & !arrow_fast;
                    while prefix_fixup != 0 {
                        let i0 = prefix_fixup.trailing_zeros() as usize;
                        let remaining_fixup = prefix_fixup & (prefix_fixup - 1);
                        if remaining_fixup != 0 {
                            let i1 = remaining_fixup.trailing_zeros() as usize;
                            prefix_fixup = remaining_fixup & (remaining_fixup - 1);
                            let t0 = tok_base + i0;
                            let t1 = tok_base + i1;
                            let s0 = *starts_base.add(t0) as usize;
                            let e0 = *starts_base.add(t0 + 1) as usize;
                            let s1 = *starts_base.add(t1) as usize;
                            let e1 = *starts_base.add(t1 + 1) as usize;
                            let w0 =
                                std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>()).to_le();
                            let w1 =
                                std::ptr::read_unaligned(bytes_ptr.add(s1).cast::<u64>()).to_le();
                            *kinds_ptr.add(t0) = resolve_fast(w0, s0, e0 - s0, identifier_kind);
                            *kinds_ptr.add(t1) = resolve_fast(w1, s1, e1 - s1, identifier_kind);
                        } else {
                            prefix_fixup = 0;
                            let t0 = tok_base + i0;
                            let s0 = *starts_base.add(t0) as usize;
                            let e0 = *starts_base.add(t0 + 1) as usize;
                            let w0 =
                                std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>()).to_le();
                            *kinds_ptr.add(t0) = resolve_fast(w0, s0, e0 - s0, identifier_kind);
                        }
                    }

                    let special_handled = dec_suffix_fast
                        | dec_2d_fast
                        | dotdot_fast
                        | lesseq_fast
                        | line_comment_fast;
                    let mut special_fixup =
                        (_mm512_movepi8_mask(wide_kinds) & wide_in_tokens) & !special_handled;
                    while special_fixup != 0 {
                        let local_idx = special_fixup.trailing_zeros() as usize;
                        special_fixup &= special_fixup - 1;
                        let tok_idx = tok_base + local_idx;
                        let token_start = *starts_base.add(tok_idx) as usize;
                        let token_end = *starts_base.add(tok_idx + 1) as usize;
                        let first = *bytes_ptr.add(token_start);
                        *kinds_ptr.add(tok_idx) =
                            resolve_special(tok_idx, token_start, token_end, first);
                    }

                    local += 64;
                    word_idx += 1;
                }
                tile_tok_start += tile_len;
            }};
        }

        for chunk_idx in 0..safe_chunks {
            let mask = *masks_ptr.add(chunk_idx);
            if mask == 0 {
                offsets = _mm512_add_epi32(offsets, step_64);
                continue;
            }

            // Compact `u32` byte offsets for this chunk first so `starts[tile_tok_start + tile_len]`
            // (the sentinel end for the previous tile's last token) is guaranteed valid before flush.
            let prev_out = starts_out;
            let m0 = mask as u16;
            let c0 = _mm512_maskz_compress_epi32(m0, offsets);
            _mm512_storeu_si512(starts_out.cast(), c0);
            starts_out = starts_out.add(m0.count_ones() as usize);

            let o1 = _mm512_add_epi32(offsets, step_16);
            let m1 = (mask >> 16) as u16;
            let c1 = _mm512_maskz_compress_epi32(m1, o1);
            _mm512_storeu_si512(starts_out.cast(), c1);
            starts_out = starts_out.add(m1.count_ones() as usize);

            let o2 = _mm512_add_epi32(o1, step_16);
            let m2 = (mask >> 32) as u16;
            let c2 = _mm512_maskz_compress_epi32(m2, o2);
            _mm512_storeu_si512(starts_out.cast(), c2);
            starts_out = starts_out.add(m2.count_ones() as usize);

            let o3 = _mm512_add_epi32(o2, step_16);
            let m3 = (mask >> 48) as u16;
            let c3 = _mm512_maskz_compress_epi32(m3, o3);
            _mm512_storeu_si512(starts_out.cast(), c3);
            starts_out = starts_out.add(m3.count_ones() as usize);

            offsets = _mm512_add_epi32(o3, step_16);
            let count = starts_out.offset_from(prev_out) as usize;

            if tile_len >= TILE_FLUSH_THRESHOLD {
                flush_tile!();
                tile_len = 0;
                *tile_wide_ptr = 0;
                *tile_w2_ptr = 0;
            }

            let chunk_ptr = bytes_ptr.add(chunk_idx * 64);
            let chunk_bytes = _mm512_loadu_si512(chunk_ptr.cast());
            let chunk_bytes_1 = _mm512_loadu_si512(chunk_ptr.add(1).cast());
            let first_bytes = _mm512_maskz_compress_epi8(mask, chunk_bytes);
            let second_bytes = _mm512_maskz_compress_epi8(mask, chunk_bytes_1);
            _mm512_storeu_si512(tile_first_ptr.add(tile_len).cast(), first_bytes);
            _mm512_storeu_si512(tile_second_ptr.add(tile_len).cast(), second_bytes);

            let next_mask = *masks_ptr.add(chunk_idx + 1);
            let sm1 = (mask >> 1) | ((next_mask & 1) << 63);
            let sm2 = (mask >> 2) | ((next_mask & 3) << 62);
            let wide_in_chunk = mask & !sm1;
            let width2_in_chunk = wide_in_chunk & sm2;
            let wide_in_tokens = _pext_u64(wide_in_chunk, mask);
            let width2_in_tokens = _pext_u64(width2_in_chunk, mask);

            let word_idx = tile_len >> 6;
            let bit_off = tile_len & 63;
            *tile_wide_ptr.add(word_idx) |= wide_in_tokens << bit_off;
            *tile_wide_ptr.add(word_idx + 1) = (wide_in_tokens >> 1) >> (63 - bit_off);
            *tile_w2_ptr.add(word_idx) |= width2_in_tokens << bit_off;
            *tile_w2_ptr.add(word_idx + 1) = (width2_in_tokens >> 1) >> (63 - bit_off);

            tile_len += count;
        }

        // Finish compacting remaining tail masks and write the sentinel `source_len` before
        // flushing the final tile so `starts[last_token + 1]` is populated.
        let tail_written = compact_masks_raw_avx512(
            &starts_masks[safe_chunks..],
            (safe_chunks * 64) as u32,
            starts_out,
        );
        let total_written = starts_out.offset_from(starts_base) as usize + tail_written;
        debug_assert_eq!(total_written, token_count);
        *starts_base.add(total_written) = source_len as u32;
        starts.set_len(total_written + 1);

        if tile_len > 0 {
            flush_tile!();
        }

        kinds.set_len(tile_tok_start);
        tile_tok_start
    }
}

#[inline(always)]
pub(in crate::simd) unsafe fn compact_masks_raw(
    masks: &[u64],
    base_offset: u32,
    out: *mut u32,
) -> usize {
    if std::is_x86_feature_detected!("avx512f")
        && std::is_x86_feature_detected!("bmi1")
        && std::is_x86_feature_detected!("popcnt")
    {
        // SAFETY: AVX-512F, BMI1, and POPCNT verified at runtime; caller reserved `token_count + 17` slots.
        unsafe { compact_masks_raw_avx512(masks, base_offset, out) }
    } else if std::is_x86_feature_detected!("avx2")
        && std::is_x86_feature_detected!("bmi1")
        && std::is_x86_feature_detected!("popcnt")
    {
        // SAFETY: AVX2, BMI1, and POPCNT verified at runtime; caller reserved `token_count + 17` slots.
        unsafe { crate::simd_avx2_pass2::compact_masks_raw_avx2(masks, base_offset, out) }
    } else {
        unsupported_x86_simd("AVX-512F or AVX2 + BMI1 + POPCNT")
    }
}

#[target_feature(enable = "avx512f,bmi1,popcnt")]
unsafe fn compact_masks_raw_avx512(masks: &[u64], base_offset: u32, mut out: *mut u32) -> usize {
    unsafe {
        let start = out;
        let lane_indices = _mm512_add_epi32(
            _mm512_set1_epi32(base_offset as i32),
            _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0),
        );
        let step_16 = _mm512_set1_epi32(16);
        let step_64 = _mm512_set1_epi32(64);
        let mut offsets = lane_indices;
        for &mask in masks {
            if mask != 0 {
                let m0 = mask as u16;
                let c0 = _mm512_maskz_compress_epi32(m0, offsets);
                _mm512_storeu_si512(out.cast(), c0);
                out = out.add(m0.count_ones() as usize);

                let o1 = _mm512_add_epi32(offsets, step_16);
                let m1 = (mask >> 16) as u16;
                let c1 = _mm512_maskz_compress_epi32(m1, o1);
                _mm512_storeu_si512(out.cast(), c1);
                out = out.add(m1.count_ones() as usize);

                let o2 = _mm512_add_epi32(o1, step_16);
                let m2 = (mask >> 32) as u16;
                let c2 = _mm512_maskz_compress_epi32(m2, o2);
                _mm512_storeu_si512(out.cast(), c2);
                out = out.add(m2.count_ones() as usize);

                let o3 = _mm512_add_epi32(o2, step_16);
                let m3 = (mask >> 48) as u16;
                let c3 = _mm512_maskz_compress_epi32(m3, o3);
                _mm512_storeu_si512(out.cast(), c3);
                out = out.add(m3.count_ones() as usize);

                offsets = _mm512_add_epi32(o3, step_16);
            } else {
                offsets = _mm512_add_epi32(offsets, step_64);
            }
        }
        out.offset_from(start) as usize
    }
}
