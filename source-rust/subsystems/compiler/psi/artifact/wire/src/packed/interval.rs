//! Adaptive binary intervals for the dictionary token streams.
//! The model is local to a page. Both directions use the same interval split,
//! probability update and most-significant-byte normalization.
use crate::{CodecError, Reader};

struct Interval<'model> {
    low: u32,
    high: u32,
    probabilities: &'model mut [[u16; 256]],
}
impl<'model> Interval<'model> {
    fn new(probabilities: &'model mut [[u16; 256]]) -> Self {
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
        let probability = u64::from(self.probabilities[context][node]);
        self.low + ((u64::from(self.high - self.low) * probability) >> 12) as u32
    }
    #[inline]
    fn narrow(&mut self, context: usize, node: usize, mid: u32, one: bool) {
        let probability = &mut self.probabilities[context][node];
        let previous = *probability;
        self.low = if one { mid + 1 } else { self.low };
        self.high = if one { self.high } else { mid };
        *probability = if one {
            previous - (previous >> 5)
        } else {
            previous + ((4096 - previous) >> 5)
        };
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
    pub(super) fn new(probabilities: &'model mut [[u16; 256]], emit: Emit) -> Self {
        Self {
            interval: Interval::new(probabilities),
            emit,
            emitted: 0,
        }
    }
    pub(super) fn byte(&mut self, context: usize, byte: u8) {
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
        probabilities: &'model mut [[u16; 256]],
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
