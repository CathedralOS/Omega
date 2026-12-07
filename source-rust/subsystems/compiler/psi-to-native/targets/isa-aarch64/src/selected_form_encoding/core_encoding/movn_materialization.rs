use super::super::enc;

pub(crate) fn append_canonical_materialization(words: &mut Vec<u32>, register: u8, value: u64) {
    if value == 0 {
        words.push(enc::movz(register, 0, 0));
        return;
    }
    let chunks = [
        value as u16,
        (value >> 16) as u16,
        (value >> 32) as u16,
        (value >> 48) as u16,
    ];
    let nonzero_chunks = chunks.iter().filter(|&&chunk| chunk != 0).count();
    let non_ones_chunks = chunks.iter().filter(|&&chunk| chunk != u16::MAX).count();
    if non_ones_chunks < nonzero_chunks {
        let first = chunks
            .iter()
            .position(|&chunk| chunk != u16::MAX)
            .unwrap_or(0);
        words.push(enc::movn(register, !chunks[first], first as u8));
        for (shift, &chunk) in chunks.iter().enumerate().skip(first + 1) {
            if chunk != u16::MAX {
                words.push(enc::movk(register, chunk, shift as u8));
            }
        }
    } else {
        let first = chunks.iter().position(|&chunk| chunk != 0).unwrap_or(0);
        words.push(enc::movz(register, chunks[first], first as u8));
        for (shift, &chunk) in chunks.iter().enumerate().skip(first + 1) {
            if chunk != 0 {
                words.push(enc::movk(register, chunk, shift as u8));
            }
        }
    }
}
