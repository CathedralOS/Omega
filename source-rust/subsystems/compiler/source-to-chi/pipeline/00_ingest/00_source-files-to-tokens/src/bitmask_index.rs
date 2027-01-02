// Builds the Stage 00 2-bit/byte `NonTriviaBitmaskIndex` over 64-byte chunks and
// shares the same chunk scanner for `lex_unit_reusing`'s start-mask pass.

use source_text::Span;
use tokens::TokenKind;

use crate::compact_prefixes::is_punctuation_pair;
use crate::{ByteScanner, LexError, is_identifier_continue, simd};

/// Reusable scratch buffers for [`index_unit_non_trivia_bitmask_reusing`].
#[derive(Default)]
pub struct NonTriviaBitmaskScratch {
    starts_masks: Vec<u64>,
    non_trivia_masks: Vec<u64>,
    structure: tokens::TokenStructure,
}

/// Stage 00 dual-mask token index over a single Omega source unit (`2 bits/byte`:
/// `starts_masks` marks every token boundary for lossless spans; `non_trivia_masks`
/// clears whitespace and comment starts right inside the Stage 1 SIMD registers).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NonTriviaBitmaskIndex<'source> {
    source: &'source str,
    starts_masks: Vec<u64>,
    non_trivia_masks: Vec<u64>,
    pub(crate) structure: tokens::TokenStructure,
    token_count: usize,
    non_trivia_count: usize,
}

impl<'source> NonTriviaBitmaskIndex<'source> {
    /// Structural columns for the stream emitted by the lexer.
    pub fn structure(&self) -> &tokens::TokenStructure {
        &self.structure
    }

    pub(crate) fn parts_mut(&mut self) -> (&[u64], &[u64], &mut tokens::TokenStructure) {
        (
            &self.starts_masks,
            &self.non_trivia_masks,
            &mut self.structure,
        )
    }

    /// Returns the indexed source slice.
    #[inline(always)]
    pub fn source(&self) -> &'source str {
        self.source
    }

    /// Returns the exact total number of tokens (including trivia).
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.token_count
    }

    /// Returns the exact number of non-trivia tokens.
    #[inline(always)]
    pub fn non_trivia_len(&self) -> usize {
        self.non_trivia_count
    }

    /// Returns `true` when the source has zero tokens.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.token_count == 0
    }

    /// Returns the raw 64-byte-chunk token-start boundary bitmasks (`1 bit/byte`).
    #[inline(always)]
    pub fn starts_masks(&self) -> &[u64] {
        &self.starts_masks
    }

    /// Returns the raw 64-byte-chunk non-trivia token-start bitmasks (`1 bit/byte`).
    #[inline(always)]
    pub fn non_trivia_masks(&self) -> &[u64] {
        &self.non_trivia_masks
    }

    /// Returns the combined bitmask footprint in bytes (`2 bits/byte`).
    #[inline(always)]
    pub fn bitmask_bytes(&self) -> usize {
        (self.starts_masks.len() + self.non_trivia_masks.len()) * std::mem::size_of::<u64>()
    }

    /// Returns backing allocations to `scratch` for reuse across calls.
    #[inline(always)]
    pub fn recycle(mut self, scratch: &mut NonTriviaBitmaskScratch) {
        self.starts_masks.clear();
        self.non_trivia_masks.clear();
        self.structure.clear();
        scratch.starts_masks = self.starts_masks;
        scratch.non_trivia_masks = self.non_trivia_masks;
        scratch.structure = self.structure;
    }
}

/// Scans `source` into 1-bit/byte 64-byte chunk token-start bitmasks in `starts_masks`
/// and returns the exact total token count.
pub(crate) fn scan_unit_bitmask_into(
    source: &str,
    starts_masks: &mut Vec<u64>,
) -> Result<usize, LexError> {
    starts_masks.clear();
    if source.is_empty() {
        return Ok(0);
    }
    let chunk_count = source.len().div_ceil(64);
    starts_masks.reserve(chunk_count);

    let mut unused_non_trivia = Vec::new();
    #[cfg(target_arch = "x86_64")]
    let fast_scan_result = scan_token_masks_impl::<false>(
        source,
        simd::resolve_x86_simd_tier(),
        starts_masks,
        &mut unused_non_trivia,
    );
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    let fast_scan_result =
        scan_token_masks_impl::<false>(source, starts_masks, &mut unused_non_trivia);
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    let fast_scan_result: Result<Option<(usize, usize)>, LexError> = compile_error!(
        "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
    );

    let scan_result = match fast_scan_result {
        Ok(None) => scan_split_radix_chunks_with_non_trivia(source, |chunk_index, mask, _| {
            simd::write_reserved_mask_slot(starts_masks, chunk_index, mask);
        })
        .map(|(count, _)| count),
        Ok(Some((count, _))) => Ok(count),
        Err(error) => Err(error),
    };

    match scan_result {
        Ok(token_count) => {
            simd::set_initialized_mask_count(starts_masks, chunk_count);
            Ok(token_count)
        }
        Err(lex_error) => {
            starts_masks.clear();
            Err(lex_error)
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum NonTriviaScan {
    #[cfg_attr(
        all(target_arch = "aarch64", target_endian = "little", not(test)),
        allow(dead_code)
    )]
    SplitRadix,
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    Neon,
    #[cfg(target_arch = "x86_64")]
    X86(simd::X86SimdTier),
}

/// Builds a 2-bit/byte [`NonTriviaBitmaskIndex`] for `source`, reusing `scratch`.
pub fn index_unit_non_trivia_bitmask_reusing<'source>(
    source: &'source str,
    scratch: &mut NonTriviaBitmaskScratch,
) -> Result<NonTriviaBitmaskIndex<'source>, LexError> {
    #[cfg(target_arch = "x86_64")]
    let scan = if source.is_empty() {
        NonTriviaScan::SplitRadix
    } else {
        NonTriviaScan::X86(simd::resolve_x86_simd_tier())
    };
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    let scan = NonTriviaScan::Neon;
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    let scan = compile_error!(
        "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
    );
    index_unit_non_trivia_bitmask_with_scan(source, scan, scratch)
}

pub(super) fn index_unit_non_trivia_bitmask_with_scan<'source>(
    source: &'source str,
    scan: NonTriviaScan,
    scratch: &mut NonTriviaBitmaskScratch,
) -> Result<NonTriviaBitmaskIndex<'source>, LexError> {
    // Keep all allocations in scratch until every slot has been written.
    // A lexical error leaves empty vectors ready for the next source.
    let NonTriviaBitmaskScratch {
        starts_masks,
        non_trivia_masks,
        structure,
    } = scratch;
    starts_masks.clear();
    non_trivia_masks.clear();
    structure.clear();
    let chunk_count = source.len().div_ceil(64);
    starts_masks.reserve(chunk_count);
    non_trivia_masks.reserve(chunk_count);
    // Poison spare slots so any missing `non_trivia_masks` write fails loudly in tests.
    #[cfg(test)]
    for slot in 0..chunk_count {
        simd::write_reserved_mask_slot(starts_masks, slot, u64::MAX);
        simd::write_reserved_mask_slot(non_trivia_masks, slot, u64::MAX);
    }
    let accelerated = match scan {
        NonTriviaScan::SplitRadix => None,
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        NonTriviaScan::Neon => {
            scan_token_masks_impl::<true>(source, starts_masks, non_trivia_masks)?
        }
        #[cfg(target_arch = "x86_64")]
        NonTriviaScan::X86(tier) => {
            scan_token_masks_impl::<true>(source, tier, starts_masks, non_trivia_masks)?
        }
    };
    let (token_count, non_trivia_count) = match accelerated {
        Some(counts) => counts,
        None => {
            scan_split_radix_chunks_with_non_trivia(source, |chunk_index, mask, non_trivia| {
                simd::write_reserved_mask_slot(starts_masks, chunk_index, mask);
                simd::write_reserved_mask_slot(non_trivia_masks, chunk_index, non_trivia);
            })?
        }
    };
    simd::set_initialized_mask_count(starts_masks, chunk_count);
    simd::set_initialized_mask_count(non_trivia_masks, chunk_count);
    Ok(NonTriviaBitmaskIndex {
        source,
        starts_masks: std::mem::take(starts_masks),
        non_trivia_masks: std::mem::take(non_trivia_masks),
        structure: std::mem::take(structure),
        token_count,
        non_trivia_count,
    })
}

/// A binary or octal scan can stop before an ASCII decimal digit. Test the
/// candidate token starts with the scalar digit and suffix rules.
#[inline]
pub(crate) fn has_split_radix_in_chunk(source: &str, chunk_start: usize, starts: u64) -> bool {
    let rest = &source.as_bytes()[chunk_start..];
    let mut candidates = if let Some(block) = rest.first_chunk::<65>() {
        starts & simd::short_radix_prefix_mask(block)
    } else {
        let mut candidates = 0;
        for (offset, pair) in rest.windows(2).enumerate() {
            if simd::is_short_radix_prefix(pair[0], pair[1]) {
                candidates |= 1u64 << offset;
            }
        }
        candidates & starts
    };
    while candidates != 0 {
        let candidate = chunk_start + candidates.trailing_zeros() as usize;
        let mut scanner = ByteScanner::at(source, candidate + 1);
        scanner.scan_number(b'0');
        if source
            .as_bytes()
            .get(scanner.offset)
            .is_some_and(u8::is_ascii_digit)
        {
            return true;
        }
        candidates &= candidates - 1;
    }
    false
}

/// A radix digit can start a token in the middle of an identifier-class run. Scan
/// such sources in token order so the split also takes effect across chunk boundaries
/// and so later numeric suffixes and errors are resolved by the scalar scanner.
#[cold]
pub(crate) fn scan_split_radix_chunks_with_non_trivia(
    source: &str,
    mut emit_chunk: impl FnMut(usize, u64, u64),
) -> Result<(usize, usize), LexError> {
    let bytes = source.as_bytes();
    let mut scanner = ByteScanner::new(source);
    let mut chunk_index = 0;
    let mut starts = 0;
    let mut non_trivia = 0;
    let mut count = 0;
    let mut non_trivia_count = 0;
    while scanner.offset < bytes.len() {
        let start = scanner.offset;
        while chunk_index < start / 64 {
            emit_chunk(chunk_index, starts, non_trivia);
            chunk_index += 1;
            starts = 0;
            non_trivia = 0;
        }
        let bit = 1u64 << (start % 64);
        starts |= bit;
        count += 1;
        scanner.offset += 1;
        let is_trivia = if bytes[start] == b'"' {
            scanner.scan_quoted_validate(start)?;
            false
        } else {
            scanner.scan_token(start, bytes[start])?.is_trivia()
        };
        if !is_trivia {
            non_trivia |= bit;
            non_trivia_count += 1;
        }
    }
    while chunk_index < bytes.len().div_ceil(64) {
        emit_chunk(chunk_index, starts, non_trivia);
        chunk_index += 1;
        starts = 0;
        non_trivia = 0;
    }
    Ok((count, non_trivia_count))
}

fn fixup_colon_runs(mut column: u64, starts: &mut u64) {
    while column != 0 {
        let bit_pos = column.trailing_zeros() as usize;
        if bit_pos + 1 < 64 && ((column >> (bit_pos + 1)) & 1) != 0 {
            *starts &= !(1u64 << (bit_pos + 1));
            column &= !(3u64 << bit_pos);
        } else {
            column &= column - 1;
        }
    }
}

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
/// Runs the hoisted-register clean and special scanners over 64-byte chunks.
/// When `TRACK_NON_TRIVIA` is `false`, `non_trivia_masks` is untouched and
/// non-trivia writes compile out.
fn scan_token_masks_impl<const TRACK_NON_TRIVIA: bool>(
    source: &str,
    #[cfg(target_arch = "x86_64")] x86_tier: simd::X86SimdTier,
    starts_masks: &mut Vec<u64>,
    non_trivia_masks: &mut Vec<u64>,
) -> Result<Option<(usize, usize)>, LexError> {
    if source.starts_with('\u{feff}') {
        return Ok(None);
    }
    let bytes = source.as_bytes();
    let source_byte_count = bytes.len();
    if source_byte_count == 0 {
        return Ok(Some((0, 0)));
    }

    let full_chunk_count = source_byte_count / 64;
    let mut state = simd::FastScanState::default();
    let mut pending_end: usize = 0;

    while state.chunk_idx < full_chunk_count {
        while state.chunk_idx < full_chunk_count && pending_end >= (state.chunk_idx + 1) * 64 {
            simd::write_reserved_mask_slot(starts_masks, state.chunk_idx, 0);
            if TRACK_NON_TRIVIA {
                simd::write_reserved_mask_slot(non_trivia_masks, state.chunk_idx, 0);
            }
            state.previous_byte_class = 0;
            state.prev_byte = 0;
            state.chunk_idx += 1;
        }
        if state.chunk_idx >= full_chunk_count {
            break;
        }

        if pending_end <= state.chunk_idx * 64 {
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            let split_radix = if TRACK_NON_TRIVIA {
                simd::scan_fast_run_aarch64_with_non_trivia(
                    source,
                    full_chunk_count,
                    starts_masks,
                    non_trivia_masks,
                    &mut state,
                )
            } else {
                let mut hit_split = false;
                if (state.prev_in_string | state.prev_in_line_comment | state.prev_slash) == 0 {
                    if simd::scan_fast_run_aarch64(
                        source,
                        full_chunk_count,
                        starts_masks,
                        &mut state,
                    ) {
                        hit_split = true;
                    } else if state.chunk_idx >= full_chunk_count {
                        break;
                    }
                }
                if !hit_split {
                    let before_special = state.chunk_idx;
                    if simd::scan_special_run_aarch64(
                        source,
                        full_chunk_count,
                        starts_masks,
                        &mut state,
                    ) {
                        hit_split = true;
                    } else if state.chunk_idx >= full_chunk_count {
                        break;
                    } else if state.chunk_idx > before_special
                        && (state.prev_in_string | state.prev_in_line_comment | state.prev_slash)
                            == 0
                    {
                        continue;
                    }
                }
                hit_split
            };
            #[cfg(target_arch = "x86_64")]
            let split_radix = if TRACK_NON_TRIVIA {
                simd::scan_run_x86_64_with_non_trivia(
                    x86_tier,
                    source,
                    full_chunk_count,
                    starts_masks,
                    non_trivia_masks,
                    &mut state,
                )
            } else {
                simd::scan_run_x86_64(x86_tier, source, full_chunk_count, starts_masks, &mut state)
            };
            if split_radix {
                return Ok(None);
            }
            if state.chunk_idx >= full_chunk_count {
                break;
            }
        }

        let chunk_index = state.chunk_idx;
        let chunk_start = chunk_index * 64;
        let chunk_end = chunk_start + 64;

        if state.prev_in_string != 0 {
            let scan_start = if state.prev_escaped != 0 {
                chunk_start - 1
            } else {
                chunk_start
            };
            let mut scanner = ByteScanner::at(source, scan_start);
            scanner.scan_quoted_validate(state.open_string_start)?;
            pending_end = scanner.offset;
            state.prev_in_string = 0;
            state.prev_escaped = 0;
            state.previous_byte_class = 0;
            state.prev_byte = 0;
        } else if state.prev_in_line_comment != 0 {
            let remaining_bytes = &bytes[chunk_start..];
            pending_end = chunk_start
                + crate::find_byte(b'\n', remaining_bytes).unwrap_or(remaining_bytes.len());
            state.prev_in_line_comment = 0;
            state.previous_byte_class = 0;
            state.prev_byte = 0;
        } else if state.prev_slash != 0 {
            let previous_byte_offset = chunk_start - 1;
            let mut scanner = ByteScanner::at(source, chunk_start);
            let _ = scanner.scan_token(previous_byte_offset, b'/')?;
            pending_end = scanner.offset;
            state.prev_slash = 0;
            state.previous_byte_class = 0;
            state.prev_byte = 0;
        }

        if pending_end >= chunk_end {
            simd::write_reserved_mask_slot(starts_masks, chunk_index, 0);
            if TRACK_NON_TRIVIA {
                simd::write_reserved_mask_slot(non_trivia_masks, chunk_index, 0);
            }
            state.previous_byte_class = 0;
            state.prev_byte = 0;
            state.chunk_idx += 1;
            continue;
        }

        let chunk: &[u8; 64] = bytes[chunk_start..chunk_end]
            .try_into()
            .expect("aligned 64-byte chunk");
        let masks = simd::classify_chunk64_sol(chunk);
        let previous_whitespace_carry = (state.previous_byte_class & simd::CLS_WS) as u64;
        let previous_identifier_continuation_carry =
            ((state.previous_byte_class & simd::CLS_IDENT) >> 1) as u64;
        let previous_colon_carry = ((state.previous_byte_class & simd::CLS_COLON) >> 2) as u64;
        let previous_multibyte_punctuation_carry =
            ((state.previous_byte_class & simd::CLS_MM) >> 3) as u64;

        let possible_multibyte_punctuation = (previous_multibyte_punctuation_carry
            & ((masks.maybe_multi | masks.ident_cont) & 1))
            != 0
            && (is_maybe_multi_non_colon(bytes[chunk_start])
                || (bytes[chunk_start - 1] == b'.' && bytes[chunk_start].is_ascii_digit()));
        let possible_float_continuation =
            (previous_identifier_continuation_carry & (masks.maybe_multi & 1)) != 0
                && matches!(bytes[chunk_start], b'.' | b'+' | b'-');

        let (
            starts,
            non_trivia,
            next_whitespace_carry,
            next_identifier_continuation_carry,
            next_multibyte_punctuation_carry,
            next_colon_carry,
        ) = process_masked_chunk_with_non_trivia(
            source,
            chunk_start,
            chunk,
            masks,
            starts_masks,
            previous_whitespace_carry,
            previous_identifier_continuation_carry,
            previous_colon_carry,
            possible_multibyte_punctuation,
            possible_float_continuation,
            &mut pending_end,
        )?;
        if masks.has_digit && has_split_radix_in_chunk(source, chunk_start, starts) {
            return Ok(None);
        }
        simd::write_reserved_mask_slot(starts_masks, chunk_index, starts);
        state.token_count += starts.count_ones() as usize;
        if TRACK_NON_TRIVIA {
            simd::write_reserved_mask_slot(non_trivia_masks, chunk_index, non_trivia);
            state.non_trivia_count += non_trivia.count_ones() as usize;
        }
        if (next_whitespace_carry
            | next_identifier_continuation_carry
            | next_multibyte_punctuation_carry
            | next_colon_carry)
            != 0
        {
            let last_byte = bytes[chunk_end - 1];
            state.prev_byte = last_byte;
            state.previous_byte_class = simd::ascii_class_byte(last_byte);
        } else {
            state.prev_byte = 0;
            state.previous_byte_class = 0;
        }
        state.chunk_idx += 1;
    }

    let tail_start = full_chunk_count * 64;
    if state.prev_in_string != 0 {
        let scan_start = if state.prev_escaped != 0 {
            tail_start - 1
        } else {
            tail_start
        };
        let mut scanner = ByteScanner::at(source, scan_start);
        scanner.scan_quoted_validate(state.open_string_start)?;
        pending_end = scanner.offset;
        state.previous_byte_class = 0;
        state.prev_byte = 0;
    } else if state.prev_in_line_comment != 0 {
        let remaining_bytes = &bytes[tail_start..];
        pending_end =
            tail_start + crate::find_byte(b'\n', remaining_bytes).unwrap_or(remaining_bytes.len());
        state.previous_byte_class = 0;
        state.prev_byte = 0;
    } else if state.prev_slash != 0 {
        let previous_byte_offset = tail_start - 1;
        let mut scanner = ByteScanner::at(source, tail_start);
        let _ = scanner.scan_token(previous_byte_offset, b'/')?;
        pending_end = scanner.offset;
        state.previous_byte_class = 0;
        state.prev_byte = 0;
    }

    if tail_start < source_byte_count {
        let previous_whitespace_carry = (state.previous_byte_class & simd::CLS_WS) as u64;
        let previous_identifier_continuation_carry =
            ((state.previous_byte_class & simd::CLS_IDENT) >> 1) as u64;
        let previous_punctuation_or_colon_carry =
            (((state.previous_byte_class & simd::CLS_MM) >> 3)
                | ((state.previous_byte_class & simd::CLS_COLON) >> 2)) as u64;
        let (starts, non_trivia, _, _, _) = scan_tail_chunk_with_non_trivia(
            source,
            tail_start,
            source_byte_count,
            starts_masks,
            previous_whitespace_carry,
            previous_identifier_continuation_carry,
            previous_punctuation_or_colon_carry,
            &mut pending_end,
        )?;
        state.token_count += starts.count_ones() as usize;
        simd::write_reserved_mask_slot(starts_masks, full_chunk_count, starts);
        if TRACK_NON_TRIVIA {
            state.non_trivia_count += non_trivia.count_ones() as usize;
            simd::write_reserved_mask_slot(non_trivia_masks, full_chunk_count, non_trivia);
        }
    }

    Ok(Some((state.token_count, state.non_trivia_count)))
}

#[inline(always)]
#[allow(clippy::ptr_arg)]
fn is_token_start_at(
    starts_masks: &Vec<u64>,
    chunk_start: usize,
    current_chunk_starts: u64,
    byte_offset: usize,
) -> bool {
    if byte_offset >= chunk_start {
        let bit_offset = byte_offset - chunk_start;
        bit_offset < 64 && ((current_chunk_starts >> bit_offset) & 1) != 0
    } else {
        let prior_chunk_index = byte_offset / 64;
        let bit_offset = byte_offset % 64;
        ((simd::read_reserved_mask_slot(starts_masks, prior_chunk_index) >> bit_offset) & 1) != 0
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments, clippy::ptr_arg)]
fn process_masked_chunk_with_non_trivia(
    source: &str,
    chunk_start: usize,
    chunk: &[u8; 64],
    masks: simd::SolChunkMasks,
    starts_masks: &Vec<u64>,
    previous_whitespace_carry: u64,
    previous_identifier_continuation_carry: u64,
    previous_colon_carry: u64,
    boundary_mm: bool,
    boundary_float: bool,
    pending_end: &mut usize,
) -> Result<(u64, u64, u64, u64, u64, u64), LexError> {
    let bytes = source.as_bytes();
    let chunk_end = chunk_start + 64;

    // Step 1: Resolve any token crossing in from `chunk_start - 1`.
    let resume_bit = if *pending_end > chunk_start {
        *pending_end - chunk_start
    } else if boundary_mm {
        let prev_pos = chunk_start - 1;
        let mut sc = ByteScanner::at(source, prev_pos + 1);
        let _ = sc.scan_token(prev_pos, bytes[prev_pos])?;
        if sc.offset >= chunk_end {
            *pending_end = sc.offset;
            return Ok((0, 0, 0, 0, 0, 0));
        }
        sc.offset.saturating_sub(chunk_start)
    } else if boundary_float {
        let mut tok_start = chunk_start - 1;
        while tok_start > 0 && is_identifier_continue(bytes[tok_start - 1]) {
            tok_start -= 1;
        }
        if is_token_start_at(starts_masks, chunk_start, 0, tok_start)
            && bytes[tok_start].is_ascii_digit()
        {
            let mut sc = ByteScanner::at(source, tok_start + 1);
            sc.scan_number(bytes[tok_start]);
            if sc.offset >= chunk_end {
                *pending_end = sc.offset;
                return Ok((0, 0, 0, 0, 0, 0));
            }
            sc.offset.saturating_sub(chunk_start)
        } else {
            0
        }
    } else {
        0
    };

    // Step 2: Mask out `< resume_bit` and any complex spans (`//`, `/*...*/`, `"..."`, `/`, `#`).
    let mut mask_out = if resume_bit == 0 {
        0u64
    } else {
        (1u64 << resume_bit) - 1
    };
    let mut complex_starts = 0u64;
    let mut comment_starts = 0u64;

    if masks.has_complex {
        let mut remaining_complex = simd::complex_mask64(chunk) & !mask_out;
        while remaining_complex != 0 {
            let bit_pos = remaining_complex.trailing_zeros() as usize;
            let abs = chunk_start + bit_pos;
            let byte = bytes[abs];
            match byte {
                b'/' => {
                    complex_starts |= 1u64 << bit_pos;
                    match bytes.get(abs + 1).copied() {
                        Some(b'/') => {
                            comment_starts |= 1u64 << bit_pos;
                            let rest = &bytes[abs + 2..];
                            let end = abs + 2 + crate::find_byte(b'\n', rest).unwrap_or(rest.len());
                            let high_bit = end.min(chunk_end) - chunk_start;
                            mask_out |= bit_range(bit_pos, high_bit);
                            if end >= chunk_end {
                                *pending_end = end;
                                break;
                            }
                            remaining_complex &= u64::MAX << high_bit;
                        }
                        Some(b'*') => {
                            comment_starts |= 1u64 << bit_pos;
                            let mut sc = ByteScanner::at(source, abs + 2);
                            sc.scan_block_comment(abs)?;
                            let end = sc.offset;
                            let high_bit = end.min(chunk_end) - chunk_start;
                            mask_out |= bit_range(bit_pos, high_bit);
                            if end >= chunk_end {
                                *pending_end = end;
                                break;
                            }
                            remaining_complex &= u64::MAX << high_bit;
                        }
                        Some(b'%' | b'|' | b'!' | b'=') => {
                            let end = abs + 2;
                            let high_bit = end.min(chunk_end) - chunk_start;
                            mask_out |= bit_range(bit_pos, high_bit);
                            if end >= chunk_end {
                                *pending_end = end;
                                break;
                            }
                            remaining_complex &= u64::MAX << high_bit;
                        }
                        _ => {
                            mask_out |= 1u64 << bit_pos;
                            remaining_complex &= remaining_complex - 1;
                        }
                    }
                }
                b'"' => {
                    // Reject `r"` or `r###"` raw strings with the exact `r..quote+1` span.
                    if abs > 0 && matches!(bytes[abs - 1], b'r' | b'#') {
                        let mut raw_start = abs;
                        while raw_start > 0 && bytes[raw_start - 1] == b'#' {
                            raw_start -= 1;
                        }
                        if raw_start > 0
                            && bytes[raw_start - 1] == b'r'
                            && (raw_start == 1 || !is_identifier_continue(bytes[raw_start - 2]))
                        {
                            return Err(LexError::outside_lexical_profile(Span::new(
                                raw_start - 1,
                                abs + 1,
                            )));
                        }
                    }
                    complex_starts |= 1u64 << bit_pos;
                    let mut sc = ByteScanner::at(source, abs + 1);
                    sc.scan_quoted_validate(abs)?;
                    let end = sc.offset;
                    let high_bit = end.min(chunk_end) - chunk_start;
                    mask_out |= bit_range(bit_pos, high_bit);
                    if end >= chunk_end {
                        *pending_end = end;
                        break;
                    }
                    remaining_complex &= u64::MAX << high_bit;
                }
                b'#' => {
                    if abs > 0
                        && bytes[abs - 1] == b'r'
                        && (abs == 1 || !is_identifier_continue(bytes[abs - 2]))
                    {
                        let sc = ByteScanner::at(source, abs);
                        if let Some(raw_end) = sc.raw_quote_end() {
                            return Err(LexError::outside_lexical_profile(Span::new(
                                abs - 1,
                                raw_end,
                            )));
                        }
                    }
                    complex_starts |= 1u64 << bit_pos;
                    mask_out |= 1u64 << bit_pos;
                    remaining_complex &= remaining_complex - 1;
                }
                _ => {
                    let character = source[abs..].chars().next().unwrap();
                    return Err(LexError::outside_lexical_profile(Span::new(
                        abs,
                        abs + character.len_utf8(),
                    )));
                }
            }
        }
    }

    // Step 3: Run the exact same SIMD start formula on all active (unmasked) bytes.
    let active = !mask_out;
    let ws = masks.ws & active;
    let id = masks.ident_cont & active;
    let mm = masks.maybe_multi & active;
    let column = masks.colon & active;

    let active_whitespace_carry = if (active & 1) != 0 {
        previous_whitespace_carry
    } else {
        0
    };
    let active_identifier_continuation_carry = if (active & 1) != 0 {
        previous_identifier_continuation_carry
    } else {
        0
    };
    let active_colon_carry = if (active & 1) != 0 {
        previous_colon_carry
    } else {
        0
    };
    let ws_starts = ws & !((ws << 1) | active_whitespace_carry);
    let id_starts = id & !((id << 1) | active_identifier_continuation_carry);
    let mut starts = ((ws_starts | id_starts | !(ws | id)) & active) | complex_starts;

    let col_merged_0 = active_colon_carry & (column & 1);
    starts &= !col_merged_0;
    let eff_colon = column & !col_merged_0;
    let cc = eff_colon & (eff_colon >> 1);
    if (cc & (cc >> 1)) == 0 {
        starts &= !(cc << 1);
    } else {
        fixup_colon_runs(eff_colon, &mut starts);
    }

    let mm_pair = mm & (mm >> 1);
    if mm_pair != 0 {
        fixup_mm_pairs(bytes, chunk_start, mm_pair, &mut starts, pending_end);
    }

    if masks.has_digit && (mm & ((id >> 1) | (id << 1))) != 0 {
        fixup_floats_in_chunk(
            source,
            chunk_start,
            starts_masks,
            id,
            mm,
            &mut starts,
            pending_end,
        );
    }

    let non_trivia = starts & !(ws | comment_starts);
    if *pending_end > chunk_end {
        Ok((starts, non_trivia, 0, 0, 0, 0))
    } else {
        Ok((
            starts,
            non_trivia,
            ws >> 63,
            id >> 63,
            (mm & starts) >> 63,
            (column & starts) >> 63,
        ))
    }
}

#[inline(always)]
fn bit_range(low_bit: usize, high_bit: usize) -> u64 {
    debug_assert!(low_bit <= high_bit && high_bit <= 64);
    let bit_count = high_bit - low_bit;
    if bit_count == 0 {
        0
    } else if bit_count >= 64 {
        u64::MAX
    } else {
        ((1u64 << bit_count) - 1) << low_bit
    }
}

#[inline(always)]
fn fixup_mm_pairs(
    bytes: &[u8],
    chunk_start: usize,
    mut pm: u64,
    starts: &mut u64,
    pending_end: &mut usize,
) {
    while pm != 0 {
        let punctuation_offset = pm.trailing_zeros() as usize;
        let punctuation_byte_index = chunk_start + punctuation_offset;
        let punctuation_word = u16::from_le_bytes([
            bytes[punctuation_byte_index],
            bytes[punctuation_byte_index + 1],
        ]);
        let is_pair = is_punctuation_pair(punctuation_word);
        if is_pair {
            *starts &= !(1u64 << (punctuation_offset + 1));
            pm &= !(1u64 << (punctuation_offset + 1));
        } else if punctuation_word == u16::from_le_bytes(*b"..") {
            *starts &= !(1u64 << (punctuation_offset + 1));
            pm &= !(1u64 << (punctuation_offset + 1));
            if bytes.get(punctuation_byte_index + 2) == Some(&b'=') {
                if punctuation_offset + 2 < 64 {
                    *starts &= !(1u64 << (punctuation_offset + 2));
                    pm &= !(1u64 << (punctuation_offset + 2));
                } else {
                    *pending_end = punctuation_byte_index + 3;
                }
            }
        } else if punctuation_word == u16::from_le_bytes(*b"<<") {
            *starts &= !(1u64 << (punctuation_offset + 1));
            pm &= !(1u64 << (punctuation_offset + 1));
            if matches!(
                bytes.get(punctuation_byte_index + 2),
                Some(b'%' | b'|' | b'!')
            ) {
                if punctuation_offset + 2 < 64 {
                    *starts &= !(1u64 << (punctuation_offset + 2));
                    pm &= !(1u64 << (punctuation_offset + 2));
                } else {
                    *pending_end = punctuation_byte_index + 3;
                }
            }
        }
        pm &= pm - 1;
    }
}

#[inline(always)]
fn is_maybe_multi_non_colon(byte: u8) -> bool {
    matches!(
        byte,
        b'&' | b'=' | b'!' | b'>' | b'|' | b'+' | b'-' | b'*' | b'%' | b'<' | b'.'
    )
}

#[cold]
#[inline(never)]
#[allow(clippy::ptr_arg)]
fn fixup_floats_in_chunk(
    source: &str,
    chunk_start: usize,
    starts_masks: &Vec<u64>,
    ident_cont: u64,
    float_punct: u64,
    starts: &mut u64,
    pending_end: &mut usize,
) {
    let bytes = source.as_bytes();
    let chunk_end = chunk_start + 64;
    let mut candidates = float_punct & ((ident_cont >> 1) | (ident_cont << 1));

    while candidates != 0 {
        let bit_pos = candidates.trailing_zeros() as usize;
        candidates &= candidates - 1;
        let abs = chunk_start + bit_pos;
        let byte = bytes[abs];
        if byte != b'.' && byte != b'+' && byte != b'-' {
            continue;
        }
        if ((*starts >> bit_pos) & 1) == 0 {
            continue;
        }
        if byte == b'.' {
            let mut tok_start = abs;
            while tok_start > 0 && is_identifier_continue(bytes[tok_start - 1]) {
                tok_start -= 1;
            }
            if tok_start < abs
                && is_token_start_at(starts_masks, chunk_start, *starts, tok_start)
                && bytes[tok_start].is_ascii_digit()
            {
                let mut sc = ByteScanner::at(source, tok_start + 1);
                sc.scan_number(bytes[tok_start]);
                if sc.offset > abs {
                    clear_range_in_chunk(
                        chunk_start,
                        chunk_end,
                        abs,
                        sc.offset,
                        starts,
                        pending_end,
                    );
                    continue;
                }
            }
            if bytes.get(abs + 1).is_some_and(u8::is_ascii_digit) {
                let mut sc = ByteScanner::at(source, abs + 1);
                sc.scan_number(b'.');
                if sc.offset > abs + 1 {
                    clear_range_in_chunk(
                        chunk_start,
                        chunk_end,
                        abs + 1,
                        sc.offset,
                        starts,
                        pending_end,
                    );
                }
            }
        } else if abs > 0 && matches!(bytes[abs - 1], b'e' | b'E') {
            let mut tok_start = abs - 1;
            while tok_start > 0 && is_identifier_continue(bytes[tok_start - 1]) {
                tok_start -= 1;
            }
            if is_token_start_at(starts_masks, chunk_start, *starts, tok_start)
                && bytes[tok_start].is_ascii_digit()
            {
                let mut sc = ByteScanner::at(source, tok_start + 1);
                sc.scan_number(bytes[tok_start]);
                if sc.offset > abs {
                    clear_range_in_chunk(
                        chunk_start,
                        chunk_end,
                        abs,
                        sc.offset,
                        starts,
                        pending_end,
                    );
                }
            }
        }
    }
}

#[inline(always)]
fn clear_range_in_chunk(
    chunk_start: usize,
    chunk_end: usize,
    clear_from: usize,
    clear_to: usize,
    starts: &mut u64,
    pending_end: &mut usize,
) {
    let first_bit_offset = clear_from.max(chunk_start) - chunk_start;
    let end_bit_offset = clear_to.min(chunk_end) - chunk_start;
    if first_bit_offset < end_bit_offset {
        *starts &= !bit_range(first_bit_offset, end_bit_offset);
    }
    if clear_to > chunk_end && clear_to > *pending_end {
        *pending_end = clear_to;
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments, clippy::ptr_arg)]
fn scan_tail_chunk_with_non_trivia(
    source: &str,
    chunk_start: usize,
    chunk_end: usize,
    starts_masks: &Vec<u64>,
    previous_whitespace_carry: u64,
    previous_identifier_continuation_carry: u64,
    previous_multibyte_punctuation_carry: u64,
    pending_end: &mut usize,
) -> Result<(u64, u64, u64, u64, u64), LexError> {
    let bytes = source.as_bytes();

    // Step 1: Determine exact `byte_offset` where the first new token in `[chunk_start..chunk_end)` begins,
    // handling any token that started before `chunk_start` and extends into this chunk.
    let mut byte_offset = if *pending_end > chunk_start {
        if *pending_end >= chunk_end {
            return Ok((0, 0, 0, 0, 0));
        }
        *pending_end
    } else if previous_multibyte_punctuation_carry == 1 {
        let previous_byte_offset = chunk_start - 1;
        let mut scanner = ByteScanner::at(source, previous_byte_offset + 1);
        let _ = scanner.scan_token(previous_byte_offset, bytes[previous_byte_offset])?;
        if scanner.offset >= chunk_end {
            *pending_end = scanner.offset;
            return Ok((0, 0, 0, 0, 0));
        }
        scanner.offset.max(chunk_start)
    } else if previous_whitespace_carry == 1
        && matches!(bytes[chunk_start], b' ' | b'\t' | b'\r' | b'\n')
    {
        let mut continuation_byte_offset = chunk_start + 1;
        while continuation_byte_offset < chunk_end
            && matches!(
                bytes[continuation_byte_offset],
                b' ' | b'\t' | b'\r' | b'\n'
            )
        {
            continuation_byte_offset += 1;
        }
        if continuation_byte_offset >= chunk_end {
            return Ok((0, 0, 1, 0, 0));
        }
        continuation_byte_offset
    } else if previous_identifier_continuation_carry == 1 {
        // Check cross-chunk raw-string refusal (`r` at chunk_start - 1 followed by `"` or `#..."`).
        if matches!(bytes[chunk_start], b'"' | b'#') {
            let mut token_start_offset = chunk_start - 1;
            while token_start_offset > 0 && is_identifier_continue(bytes[token_start_offset - 1]) {
                token_start_offset -= 1;
            }
            if token_start_offset == chunk_start - 1 && bytes[token_start_offset] == b'r' {
                let scanner = ByteScanner::at(source, chunk_start);
                if let Some(raw_string_end_offset) = scanner.raw_quote_end() {
                    return Err(LexError::outside_lexical_profile(Span::new(
                        token_start_offset,
                        raw_string_end_offset,
                    )));
                }
            }
        }
        if is_identifier_continue(bytes[chunk_start])
            || matches!(bytes[chunk_start], b'.' | b'+' | b'-')
        {
            let mut token_start_offset = chunk_start - 1;
            while token_start_offset > 0 && is_identifier_continue(bytes[token_start_offset - 1]) {
                token_start_offset -= 1;
            }
            if is_token_start_at(starts_masks, chunk_start, 0, token_start_offset)
                && bytes[token_start_offset].is_ascii_digit()
            {
                let mut scanner = ByteScanner::at(source, token_start_offset + 1);
                scanner.scan_number(bytes[token_start_offset]);
                if scanner.offset >= chunk_end {
                    *pending_end = scanner.offset;
                    return Ok((0, 0, 0, 0, 0));
                }
                scanner.offset.max(chunk_start)
            } else if is_identifier_continue(bytes[chunk_start]) {
                let mut continuation_byte_offset = chunk_start + 1;
                while continuation_byte_offset < chunk_end
                    && is_identifier_continue(bytes[continuation_byte_offset])
                {
                    continuation_byte_offset += 1;
                }
                if continuation_byte_offset >= chunk_end {
                    return Ok((0, 0, 0, 1, 0));
                }
                continuation_byte_offset
            } else {
                chunk_start
            }
        } else {
            chunk_start
        }
    } else {
        chunk_start
    };

    // Step 2: Scan tokens starting in `[byte_offset..chunk_end)` with `ByteScanner`.
    let mut starts = 0u64;
    let mut non_trivia = 0u64;
    let mut last_token_start_offset = chunk_end;
    let mut last_kind = TokenKind::Whitespace;
    let mut scanner = ByteScanner::at(source, byte_offset);

    while byte_offset < chunk_end {
        let bit = 1u64 << (byte_offset - chunk_start);
        starts |= bit;
        last_token_start_offset = byte_offset;
        let first = bytes[byte_offset];
        scanner.offset = byte_offset + 1;
        last_kind = if first == b'"' {
            scanner.scan_quoted_validate(byte_offset)?;
            TokenKind::StringLiteral
        } else {
            scanner.scan_token(byte_offset, first)?
        };
        if !last_kind.is_trivia() {
            non_trivia |= bit;
        }
        byte_offset = scanner.offset;
    }

    if byte_offset > chunk_end {
        *pending_end = byte_offset;
        return Ok((starts, non_trivia, 0, 0, 0));
    }

    // `byte_offset == chunk_end`: compute carry flags from the last token that ended exactly at `chunk_end`.
    let mut next_whitespace_carry = 0u64;
    let mut next_identifier_continuation_carry = 0u64;
    let mut next_multibyte_punctuation_carry = 0u64;
    if last_token_start_offset < chunk_end {
        let last_byte = bytes[chunk_end - 1];
        match last_kind {
            TokenKind::Whitespace => next_whitespace_carry = 1,
            TokenKind::Identifier | TokenKind::Keyword(_) | TokenKind::NumericLiteral(_) => {
                if is_identifier_continue(last_byte) {
                    next_identifier_continuation_carry = 1;
                }
            }
            TokenKind::Punctuation(_) => {
                if last_token_start_offset + 1 == chunk_end && is_maybe_multi_byte(last_byte) {
                    next_multibyte_punctuation_carry = 1;
                }
            }
            TokenKind::StringLiteral | TokenKind::Comment(_) => {}
        }
    }
    Ok((
        starts,
        non_trivia,
        next_whitespace_carry,
        next_identifier_continuation_carry,
        next_multibyte_punctuation_carry,
    ))
}

#[inline(always)]
fn is_maybe_multi_byte(byte: u8) -> bool {
    matches!(
        byte,
        b':' | b'&' | b'=' | b'!' | b'>' | b'|' | b'+' | b'-' | b'*' | b'%' | b'<' | b'.'
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use tokens::TokenScratch;

    #[test]
    fn non_trivia_bitmask_keeps_both_sides_of_a_chunk_boundary() {
        let source = format!("{}()", " ".repeat(63));
        let mut scratch = NonTriviaBitmaskScratch::default();
        let mut index =
            index_unit_non_trivia_bitmask_reusing(&source, &mut scratch).expect("valid source");
        assert_eq!(index.len(), 3);
        assert_eq!(index.non_trivia_len(), 2);
        let mut token_scratch = TokenScratch::default();
        let tokens = crate::structural_tokens(&mut index, &mut token_scratch);
        let spans: Vec<(usize, usize)> = tokens
            .starts()
            .iter()
            .zip(index.structure().ends())
            .map(|(&start, &end)| (start as usize, end as usize))
            .collect();
        assert_eq!(spans, vec![(63, 64), (64, 65)]);
        tokens.recycle(&mut token_scratch);
        index.recycle(&mut scratch);
    }

    #[test]
    fn empty_source_non_trivia_bitmask_and_clear_range_work() {
        let mut scratch = NonTriviaBitmaskScratch::default();
        let index =
            index_unit_non_trivia_bitmask_reusing("", &mut scratch).expect("empty source lexes");
        assert!(index.is_empty());
        assert_eq!(index.non_trivia_len(), 0);
        assert!(index.starts_masks().is_empty());
        assert!(index.non_trivia_masks().is_empty());

        let mut starts = u64::MAX;
        let mut pending_end = 0usize;
        clear_range_in_chunk(0, 64, 60, 70, &mut starts, &mut pending_end);
        assert_eq!(starts, bit_range(0, 60));
        assert_eq!(pending_end, 70);
    }
}
