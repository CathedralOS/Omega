use super::super::enc;

pub(crate) fn append_canonical_materialization(words: &mut Vec<u32>, register: u8, value: u64) {
    words.push(enc::movz(register, value as u16, 0));
    for shift in 1..4_u8 {
        let chunk = ((value >> (u32::from(shift) * 16)) & 0xffff) as u16;
        if chunk != 0 {
            words.push(enc::movk(register, chunk, shift));
        }
    }
}
