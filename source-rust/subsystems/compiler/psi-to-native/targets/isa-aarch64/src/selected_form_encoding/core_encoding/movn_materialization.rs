use super::super::enc;

pub(crate) fn canonical_materialization_words(register: u8, value: u64) -> ([u32; 4], usize) {
    let mut out = [0u32; 4];
    if value == 0 {
        out[0] = enc::movz(register, 0, 0);
        return (out, 1);
    }
    let chunks = [
        value as u16,
        (value >> 16) as u16,
        (value >> 32) as u16,
        (value >> 48) as u16,
    ];
    let nonzero_chunks = chunks.iter().filter(|&&chunk| chunk != 0).count();
    let non_ones_chunks = chunks.iter().filter(|&&chunk| chunk != u16::MAX).count();
    let mut len = 0usize;
    if non_ones_chunks < nonzero_chunks {
        let first = chunks
            .iter()
            .position(|&chunk| chunk != u16::MAX)
            .unwrap_or(0);
        out[len] = enc::movn(register, !chunks[first], first as u8);
        len += 1;
        for (shift, &chunk) in chunks.iter().enumerate().skip(first + 1) {
            if chunk != u16::MAX {
                out[len] = enc::movk(register, chunk, shift as u8);
                len += 1;
            }
        }
    } else {
        let first = chunks.iter().position(|&chunk| chunk != 0).unwrap_or(0);
        out[len] = enc::movz(register, chunks[first], first as u8);
        len += 1;
        for (shift, &chunk) in chunks.iter().enumerate().skip(first + 1) {
            if chunk != 0 {
                out[len] = enc::movk(register, chunk, shift as u8);
                len += 1;
            }
        }
    }
    (out, len)
}

pub(crate) fn append_canonical_materialization(words: &mut Vec<u32>, register: u8, value: u64) {
    let (materialization_words, word_count) = canonical_materialization_words(register, value);
    words.extend_from_slice(&materialization_words[..word_count]);
}
