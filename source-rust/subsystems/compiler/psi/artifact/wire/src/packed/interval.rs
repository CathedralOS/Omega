//! Adaptive binary intervals for the dictionary token streams.
//! The model is local to a page. Both directions use the same interval split,
//! probability update and most-significant-byte normalization.
use crate::CodecError;

pub(super) type ProbScratch = (Box<[[u16; 256]; super::UNIFORM]>, [u64; 5]);

pub(super) fn new_prob_scratch() -> ProbScratch {
    let table: Box<[[u16; 256]; super::UNIFORM]> = vec![[2048u16; 256]; super::UNIFORM]
        .into_boxed_slice()
        .try_into()
        .unwrap_or_else(|_| unreachable!());
    (table, [0u64; 5])
}

struct Interval<'model> {
    low: u32,
    high: u32,
    probabilities: &'model mut [[u16; 256]; super::UNIFORM],
    dirty: &'model mut [u64; 5],
}

impl<'model> Interval<'model> {
    fn new(scratch: &'model mut ProbScratch) -> Self {
        for (word_index, word) in scratch.1.iter_mut().enumerate() {
            let mut bits = *word;
            while bits != 0 {
                let bit_index = bits.trailing_zeros() as usize;
                scratch.0[word_index * 64 + bit_index].fill(2048);
                bits &= bits - 1;
            }
            *word = 0;
        }
        Self {
            low: 0,
            high: u32::MAX,
            probabilities: &mut scratch.0,
            dirty: &mut scratch.1,
        }
    }
}

pub(super) struct Encoder<'model> {
    interval: Interval<'model>,
    bytes: &'model mut Vec<u8>,
}

impl<'model> Encoder<'model> {
    pub(super) fn new(
        scratch: &'model mut ProbScratch,
        bytes: &'model mut Vec<u8>,
        capacity_hint: usize,
    ) -> Self {
        bytes.clear();
        if bytes.capacity() < capacity_hint {
            bytes.reserve(capacity_hint);
        }
        Self {
            interval: Interval::new(scratch),
            bytes,
        }
    }

    #[inline]
    pub(super) fn byte(&mut self, context: usize, byte: u8) {
        if context == super::UNIFORM {
            self.byte_uniform(byte);
            return;
        }
        let mut low = self.interval.low;
        let mut high = self.interval.high;
        let probabilities = &mut self.interval.probabilities[context];
        self.interval.dirty[context >> 6] |= 1u64 << (context & 63);
        let mut node = 1usize;
        let mut pending = [0u8; 32];
        let mut pending_len = 0usize;
        for shift in (0..8).rev() {
            let slot = node & 255;
            let probability = probabilities[slot];
            let mid = low + ((u64::from(high - low) * u64::from(probability)) >> 12) as u32;
            let one = ((byte >> shift) & 1) != 0;
            probabilities[slot] = if one {
                probability - (probability >> 5)
            } else {
                probability + ((4096 - probability) >> 5)
            };
            low = if one { mid + 1 } else { low };
            high = if one { high } else { mid };
            node = (node << 1) | usize::from(one);
            while (low ^ high) < (1 << 24) {
                pending[pending_len] = (low >> 24) as u8;
                pending_len += 1;
                low <<= 8;
                high = (high << 8) | 255;
            }
        }
        if pending_len != 0 {
            self.bytes.extend_from_slice(&pending[..pending_len]);
        }
        self.interval.low = low;
        self.interval.high = high;
    }

    #[inline]
    fn byte_uniform(&mut self, byte: u8) {
        let mut low = self.interval.low;
        let mut high = self.interval.high;
        let mut pending = [0u8; 32];
        let mut pending_len = 0usize;
        for shift in (0..8).rev() {
            let mid = low + ((high - low) >> 1);
            let one = ((byte >> shift) & 1) != 0;
            low = if one { mid + 1 } else { low };
            high = if one { high } else { mid };
            while (low ^ high) < (1 << 24) {
                pending[pending_len] = (low >> 24) as u8;
                pending_len += 1;
                low <<= 8;
                high = (high << 8) | 255;
            }
        }
        if pending_len != 0 {
            self.bytes.extend_from_slice(&pending[..pending_len]);
        }
        self.interval.low = low;
        self.interval.high = high;
    }

    pub(super) fn number(&mut self, mut context: usize, mut value: usize) {
        while value >= 128 {
            self.byte(context, value as u8 | 128);
            value >>= 7;
            context += 1;
        }
        self.byte(context, value as u8);
    }

    #[inline]
    pub(super) fn emitted(&self) -> usize {
        self.bytes.len()
    }

    pub(super) fn finish(self) -> &'model [u8] {
        self.bytes
            .extend_from_slice(&self.interval.low.to_be_bytes());
        self.bytes.as_slice()
    }
}

pub(super) struct Decoder<'bytes, 'model> {
    interval: Interval<'model>,
    input: &'bytes [u8],
    pos: usize,
    code: u32,
}

impl<'bytes, 'model> Decoder<'bytes, 'model> {
    pub(super) fn new(
        input: &'bytes [u8],
        scratch: &'model mut ProbScratch,
    ) -> Result<Self, CodecError> {
        if input.len() < 4 {
            return Err(CodecError::UnexpectedEnd);
        }
        let code = u32::from_be_bytes([input[0], input[1], input[2], input[3]]);
        Ok(Self {
            interval: Interval::new(scratch),
            input,
            pos: 4,
            code,
        })
    }

    #[inline]
    pub(super) fn byte(&mut self, context: usize) -> Result<u8, CodecError> {
        if context == super::UNIFORM {
            return self.byte_uniform();
        }
        let mut low = self.interval.low;
        let mut high = self.interval.high;
        let mut code = self.code;
        let mut pos = self.pos;
        let input = self.input;
        let probabilities = &mut self.interval.probabilities[context];
        self.interval.dirty[context >> 6] |= 1u64 << (context & 63);
        let mut node = 1usize;
        if let Some(window) = input.get(pos..pos + 32) {
            let mut consumed = 0usize;
            for _ in 0..8 {
                let slot = node & 255;
                let probability = probabilities[slot];
                let mid = low + ((u64::from(high - low) * u64::from(probability)) >> 12) as u32;
                let one = code > mid;
                probabilities[slot] = if one {
                    probability - (probability >> 5)
                } else {
                    probability + ((4096 - probability) >> 5)
                };
                low = if one { mid + 1 } else { low };
                high = if one { high } else { mid };
                node = (node << 1) | usize::from(one);
                while (low ^ high) < (1 << 24) {
                    let next = window[consumed];
                    consumed += 1;
                    low <<= 8;
                    high = (high << 8) | 255;
                    code = (code << 8) | u32::from(next);
                }
            }
            pos += consumed;
        } else {
            for _ in 0..8 {
                let slot = node & 255;
                let probability = probabilities[slot];
                let mid = low + ((u64::from(high - low) * u64::from(probability)) >> 12) as u32;
                let one = code > mid;
                probabilities[slot] = if one {
                    probability - (probability >> 5)
                } else {
                    probability + ((4096 - probability) >> 5)
                };
                low = if one { mid + 1 } else { low };
                high = if one { high } else { mid };
                node = (node << 1) | usize::from(one);
                while (low ^ high) < (1 << 24) {
                    let Some(&next) = input.get(pos) else {
                        return Err(CodecError::UnexpectedEnd);
                    };
                    pos += 1;
                    low <<= 8;
                    high = (high << 8) | 255;
                    code = (code << 8) | u32::from(next);
                }
            }
        }
        self.interval.low = low;
        self.interval.high = high;
        self.code = code;
        self.pos = pos;
        Ok(node as u8)
    }

    #[inline]
    fn byte_uniform(&mut self) -> Result<u8, CodecError> {
        let mut low = self.interval.low;
        let mut high = self.interval.high;
        let mut code = self.code;
        let mut pos = self.pos;
        let input = self.input;
        let mut node = 1usize;
        if let Some(window) = input.get(pos..pos + 32) {
            let mut consumed = 0usize;
            for _ in 0..8 {
                let mid = low + ((high - low) >> 1);
                let one = code > mid;
                low = if one { mid + 1 } else { low };
                high = if one { high } else { mid };
                node = (node << 1) | usize::from(one);
                while (low ^ high) < (1 << 24) {
                    let next = window[consumed];
                    consumed += 1;
                    low <<= 8;
                    high = (high << 8) | 255;
                    code = (code << 8) | u32::from(next);
                }
            }
            pos += consumed;
        } else {
            for _ in 0..8 {
                let mid = low + ((high - low) >> 1);
                let one = code > mid;
                low = if one { mid + 1 } else { low };
                high = if one { high } else { mid };
                node = (node << 1) | usize::from(one);
                while (low ^ high) < (1 << 24) {
                    let Some(&next) = input.get(pos) else {
                        return Err(CodecError::UnexpectedEnd);
                    };
                    pos += 1;
                    low <<= 8;
                    high = (high << 8) | 255;
                    code = (code << 8) | u32::from(next);
                }
            }
        }
        self.interval.low = low;
        self.interval.high = high;
        self.code = code;
        self.pos = pos;
        Ok(node as u8)
    }

    #[inline]
    pub(super) fn emitted(&self) -> usize {
        self.pos - 4
    }

    #[inline]
    pub(super) fn verify_exact_finish(&self) -> bool {
        self.pos == self.input.len() && self.code == self.interval.low
    }

    pub(super) fn number(&mut self, context: usize) -> Result<usize, CodecError> {
        let mut value = 0;
        for index in 0..3 {
            let byte = self.byte(context + index)?;
            if index > 0 && byte == 0 {
                return Err(CodecError::NonCanonicalEncoding);
            }
            value |= usize::from(byte & 127) << (7 * index);
            if byte < 128 {
                return Ok(value);
            }
        }
        Err(CodecError::NonCanonicalEncoding)
    }
}
