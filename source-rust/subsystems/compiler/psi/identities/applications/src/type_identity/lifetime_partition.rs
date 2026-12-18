// Canonicalizes requirement lifetime partition ordinals by first appearance (`0, 1, 2, ...`).

pub fn normalize_requirement_lifetime_partition(raw: &[u32]) -> Vec<u32> {
    if raw.is_empty() {
        return Vec::new();
    }
    let mut output = Vec::with_capacity(raw.len());
    // Track the first 32 distinct representatives on the stack to avoid a second
    // heap allocation for ordinary signatures, spilling to `overflow_reps` beyond 32.
    let mut inline_reps = [0u32; 32];
    let mut inline_len = 0usize;
    let mut overflow_reps: Vec<u32> = Vec::new();
    for &ordinal in raw {
        if let Some(index) = inline_reps[..inline_len]
            .iter()
            .position(|&rep| rep == ordinal)
        {
            output.push(index as u32);
        } else if inline_len < inline_reps.len() {
            inline_reps[inline_len] = ordinal;
            output.push(inline_len as u32);
            inline_len += 1;
        } else if let Some(index) = overflow_reps.iter().position(|&rep| rep == ordinal) {
            output.push(
                u32::try_from(inline_reps.len() + index)
                    .expect("lifetime partition index exceeds u32"),
            );
        } else {
            overflow_reps.push(ordinal);
            output.push(
                u32::try_from(inline_reps.len() + overflow_reps.len() - 1)
                    .expect("lifetime partition index exceeds u32"),
            );
        }
    }
    output
}
