//! Interpreter semantics for one instruction at a time. The inputs have already
//! been snapshotted and validated by the packed array dispatcher.
//! These are functional semantics only. They carry no native timing guarantee.

type Bytes = [u8; 16];
type Words = [u32; 4];

const fn double(byte: u8) -> u8 {
    (byte << 1) ^ if byte & 128 != 0 { 0x1b } else { 0 }
}

// Generate the two byte permutations at compile time from the Rijndael field.
// The nonzero elements are successive powers of 3. Advance the reciprocal
// in lockstep, using division by 3 in the same field.
const fn substitutions() -> [[u8; 256]; 2] {
    let mut tables = [[0; 256]; 2];
    tables[0][0] = 0x63;
    tables[1][0x63] = 0;
    let mut input = 1u8;
    let mut reciprocal = 1u8;
    loop {
        let output = reciprocal
            ^ reciprocal.rotate_left(1)
            ^ reciprocal.rotate_left(2)
            ^ reciprocal.rotate_left(3)
            ^ reciprocal.rotate_left(4)
            ^ 0x63;
        tables[0][input as usize] = output;
        tables[1][output as usize] = input;
        input ^= double(input);
        if input == 1 {
            return tables;
        }
        reciprocal ^= reciprocal << 1;
        reciprocal ^= reciprocal << 2;
        reciprocal ^= reciprocal << 4;
        if reciprocal & 128 != 0 {
            reciprocal ^= 0x09;
        }
    }
}
const SUBSTITUTIONS: [[u8; 256]; 2] = substitutions();

pub(super) fn mix_columns(mut state: Bytes, inverse: bool) -> Bytes {
    for column in state.as_chunks_mut::<4>().0 {
        if inverse {
            for index in 0..2 {
                let adjustment = double(double(column[index] ^ column[index + 2]));
                column[index] ^= adjustment;
                column[index + 2] ^= adjustment;
            }
        }
        let parity = column.iter().fold(0, |sum, byte| sum ^ byte);
        let input = *column;
        for index in 0..4 {
            column[index] ^= parity ^ double(input[index] ^ input[(index + 1) % 4]);
        }
    }
    state
}

#[derive(Clone, Copy)]
pub(super) enum KeyOrder {
    BeforeSubstitution,
    AfterMix,
    AfterSubstitution,
}

pub(super) fn aes(state: Bytes, key: Bytes, inverse: bool, order: KeyOrder) -> Bytes {
    let add_key = |bytes: Bytes| std::array::from_fn(|index| bytes[index] ^ key[index]);
    let input = match order {
        KeyOrder::BeforeSubstitution => add_key(state),
        KeyOrder::AfterMix | KeyOrder::AfterSubstitution => state,
    };
    let shifted = std::array::from_fn(|index| {
        let row = index % 4;
        let column = (index / 4 + if inverse { 4 - row } else { row }) % 4;
        SUBSTITUTIONS[usize::from(inverse)][usize::from(input[4 * column + row])]
    });
    match order {
        KeyOrder::BeforeSubstitution => shifted,
        KeyOrder::AfterMix => add_key(mix_columns(shifted, inverse)),
        KeyOrder::AfterSubstitution => add_key(shifted),
    }
}

pub(super) fn schedule_first(mut words: Words, following: Words) -> Words {
    let adjacent = [words[1], words[2], words[3], following[0]];
    for (word, next) in words.iter_mut().zip(adjacent) {
        *word = word.wrapping_add(next.rotate_right(7) ^ next.rotate_right(18) ^ (next >> 3));
    }
    words
}

pub(super) fn schedule_last(mut words: Words, tail: Words) -> Words {
    // The upper pair consumes the newly produced lower pair.
    for lane in 0..4 {
        let previous = if lane < 2 {
            tail[lane + 2]
        } else {
            words[lane - 2]
        };
        words[lane] = words[lane]
            .wrapping_add(previous.rotate_right(17) ^ previous.rotate_right(19) ^ (previous >> 10));
    }
    words
}

pub(super) fn schedule_accumulate(words: Words, middle: Words, tail: Words) -> Words {
    let addends = [middle[1], middle[2], middle[3], tail[0]];
    schedule_last(
        std::array::from_fn(|lane| words[lane].wrapping_add(addends[lane])),
        tail,
    )
}

pub(super) fn sha256(mut upper: Words, mut lower: Words, addends: &[u32]) -> (Words, Words) {
    for addend in addends {
        let [first, second, third, fourth] = upper;
        let [fifth, sixth, seventh, eighth] = lower;
        let majority = (first & second) | (third & (first | second));
        let choice = seventh ^ (fifth & (sixth ^ seventh));
        let upper_sum = first.rotate_right(2) ^ first.rotate_right(13) ^ first.rotate_right(22);
        let lower_sum = fifth.rotate_right(6) ^ fifth.rotate_right(11) ^ fifth.rotate_right(25);
        let temporary = eighth
            .wrapping_add(lower_sum)
            .wrapping_add(choice)
            .wrapping_add(*addend);
        upper = [
            temporary.wrapping_add(upper_sum).wrapping_add(majority),
            first,
            second,
            third,
        ];
        lower = [fourth.wrapping_add(temporary), fifth, sixth, seventh];
    }
    (upper, lower)
}

pub(super) fn rounds_two(destination: Words, source: Words, implicit: Words) -> Words {
    let upper = [source[3], source[2], destination[3], destination[2]];
    let lower = [source[1], source[0], destination[1], destination[0]];
    let (upper, lower) = sha256(upper, lower, &implicit[..2]);
    [lower[1], lower[0], upper[1], upper[0]]
}

#[cfg(test)]
mod tests {
    use super::*;
    fn bytes(pattern: u128) -> Bytes {
        pattern.to_be_bytes()
    }
    fn words(pattern: u128) -> Words {
        let array = bytes(pattern);
        std::array::from_fn(|lane| u32::from_le_bytes(array.as_chunks::<4>().0[lane]))
    }

    #[test]
    fn aes_key_order_and_column_mix() {
        let state = bytes(0x00112233445566778899aabbccddeeff);
        let key = bytes(0x000102030405060708090a0b0c0d0e0f);
        // Intel AES-NI intrinsic results. For AESE/AESD, XOR first and use a zero final key.
        for (inverse, order, expected) in [
            (
                false,
                KeyOrder::AfterMix,
                0x6378e4daf062fd71a50f36ffdee684ac,
            ),
            (true, KeyOrder::AfterMix, 0xdde602c226743f6f00073ca86ff44fbf),
            (
                false,
                KeyOrder::AfterSubstitution,
                0x63fdae151feb2ec4ccc899fe478f3de5,
            ),
            (
                true,
                KeyOrder::AfterSubstitution,
                0x52c8600182e69ff99fe49e762bf4dd69,
            ),
            (
                false,
                KeyOrder::BeforeSubstitution,
                0x6353e08c0960e104cd70b751bacad0e7,
            ),
            (
                true,
                KeyOrder::BeforeSubstitution,
                0x526047d0727ca0fc3a6c54171f969008,
            ),
        ] {
            assert_eq!(aes(state, key, inverse, order), bytes(expected));
        }
        assert_eq!(
            mix_columns(state, false),
            bytes(0x2277005566334411aaff88ddeebbcc99)
        );
        assert_eq!(
            mix_columns(state, true),
            bytes(0xaaff88ddeebbcc992277005566334411)
        );
    }

    #[test]
    fn sha256_message_order_and_implicit_input() {
        let state = words(0x00112233445566778899aabbccddeeff);
        let key = words(0x000102030405060708090a0b0c0d0e0f);
        let constants = words(0x9092ef4497aa8cd27856341284838281);
        assert_eq!(
            schedule_first(state, key),
            words(0xdb2c75462c7ec61781d31bedae221580)
        );
        assert_eq!(
            schedule_last(state, key),
            words(0x66d7c978299b8a3e905aec8cfef7ec1e)
        );
        assert_eq!(
            rounds_two(state, key, constants),
            words(0x2f09bdda1313fd10c247b88183587d9b)
        );
        let (upper, lower) = sha256(state, key, &constants);
        assert_eq!(upper, words(0xbeaf5b8d2bc3e1fefd253ddc85bfc33f));
        assert_eq!(lower, words(0xd2f0b05f0483ae8a7ea55ea3b56e0300));
        assert_eq!(
            schedule_accumulate(state, key, constants),
            words(0x4d9c1fdc9d0e0394fff850089ee8962b)
        );
    }
}
