//! Adaptive binary intervals for the dictionary token streams.
//! The model is local to a page. Both directions use the same interval split,
//! probability update and most-significant-byte normalization.
use crate::{CodecError, Reader};

/// Thread-reusable adaptive probability model whose dirty contexts reset to
/// `2048` in O(touched contexts) instead of allocating and filling all rows per page.
pub(super) struct ProbabilityTable {
    rows: Box<[[u16; 256]; super::UNIFORM + 1]>,
    dirty: [bool; super::UNIFORM + 1],
    dirty_contexts: Vec<u16>,
}

impl ProbabilityTable {
    pub(super) fn new() -> Self {
        let rows = vec![[2048u16; 256]; super::UNIFORM + 1]
            .into_boxed_slice()
            .try_into()
            .expect("probability table row count matches UNIFORM + 1");
        Self {
            rows,
            dirty: [false; super::UNIFORM + 1],
            dirty_contexts: Vec::with_capacity(64),
        }
    }

    #[inline]
    fn mark_dirty(&mut self, context: usize) {
        if context != super::UNIFORM && !self.dirty[context] {
            self.dirty[context] = true;
            self.dirty_contexts.push(context as u16);
        }
    }

    pub(super) fn reset(&mut self) {
        for context in self.dirty_contexts.drain(..) {
            let index = usize::from(context);
            self.rows[index].fill(2048);
            self.dirty[index] = false;
        }
    }
}

struct Interval<'model> {
    low: u32,
    high: u32,
    probabilities: &'model mut ProbabilityTable,
}
impl<'model> Interval<'model> {
    fn new(probabilities: &'model mut ProbabilityTable) -> Self {
        Self {
            low: 0,
            high: u32::MAX,
            probabilities,
        }
    }
    #[inline]
    fn split(&self, context: usize, node: usize) -> u32 {
        if context == super::UNIFORM {
            return self.low + ((self.high - self.low) >> 1);
        }
        let probability = u64::from(self.probabilities.rows[context][node]);
        self.low + ((u64::from(self.high - self.low) * probability) >> 12) as u32
    }
    #[inline]
    fn narrow(&mut self, context: usize, node: usize, mid: u32, one: bool) {
        self.low = if one { mid + 1 } else { self.low };
        self.high = if one { self.high } else { mid };
        if context != super::UNIFORM {
            let probability = &mut self.probabilities.rows[context][node];
            let previous = *probability;
            *probability = if one {
                previous - (previous >> 5)
            } else {
                previous + ((4096 - previous) >> 5)
            };
        }
    }
    #[inline]
    fn shift(&mut self) -> Option<u8> {
        if self.low ^ self.high >= 1 << 24 {
            return None;
        }
        let byte = (self.low >> 24) as u8;
        self.low <<= 8;
        self.high = (self.high << 8) | 255;
        Some(byte)
    }
}

pub(super) struct Encoder<'model, Emit> {
    interval: Interval<'model>,
    emit: Emit,
    emitted: usize,
}
impl<'model, Emit: FnMut(u8)> Encoder<'model, Emit> {
    pub(super) fn new(probabilities: &'model mut ProbabilityTable, emit: Emit) -> Self {
        Self {
            interval: Interval::new(probabilities),
            emit,
            emitted: 0,
        }
    }
    pub(super) fn byte(&mut self, context: usize, byte: u8) {
        self.interval.probabilities.mark_dirty(context);
        let mut node = 1;
        for shift in (0..8).rev() {
            let mid = self.interval.split(context, node);
            let one = (byte >> shift) & 1 != 0;
            self.interval.narrow(context, node, mid, one);
            node = node * 2 + usize::from(one);
            while let Some(high) = self.interval.shift() {
                (self.emit)(high);
                self.emitted += 1;
            }
        }
    }
    pub(super) fn number(&mut self, mut context: usize, mut value: usize) {
        while value >= 128 {
            self.byte(context, value as u8 | 128);
            value >>= 7;
            context += 1;
        }
        self.byte(context, value as u8);
    }
    pub(super) fn emitted(&self) -> usize {
        self.emitted
    }
    pub(super) fn finish(self) {
        self.interval
            .low
            .to_be_bytes()
            .into_iter()
            .for_each(self.emit);
    }
}

pub(super) struct Decoder<'bytes, 'model> {
    interval: Interval<'model>,
    bytes: Reader<'bytes>,
    code: u32,
}
impl<'bytes, 'model> Decoder<'bytes, 'model> {
    pub(super) fn new(
        input: &'bytes [u8],
        probabilities: &'model mut ProbabilityTable,
    ) -> Result<Self, CodecError> {
        let mut bytes = Reader::new(input);
        let code = u32::from_be_bytes(bytes.array()?);
        Ok(Self {
            interval: Interval::new(probabilities),
            bytes,
            code,
        })
    }
    pub(super) fn byte(&mut self, context: usize) -> Result<u8, CodecError> {
        self.interval.probabilities.mark_dirty(context);
        let mut node = 1;
        for _ in 0..8 {
            let mid = self.interval.split(context, node);
            let one = self.code > mid;
            self.interval.narrow(context, node, mid, one);
            node = node * 2 + usize::from(one);
            while self.interval.shift().is_some() {
                self.code = (self.code << 8) | u32::from(self.bytes.u8()?);
            }
        }
        Ok(node as u8)
    }
    pub(super) fn remaining(&self) -> usize {
        self.bytes.remaining()
    }
    pub(super) fn number(&mut self, context: usize) -> Result<usize, CodecError> {
        let mut value = 0;
        for index in 0..3 {
            let byte = self.byte(context + index)?;
            value |= usize::from(byte & 127) << (7 * index);
            if byte < 128 {
                return Ok(value);
            }
        }
        Err(CodecError::NonCanonicalEncoding)
    }
}
