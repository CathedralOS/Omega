// Bounded little-endian slice reader and `From` error adapters for `wire`
// decoders.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Truncated;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TakeError {
    Truncated,
    LengthOverflow,
}

pub struct Cursor<'a> {
    encoded: &'a [u8], // Borrowed wire payload slice.
    pub offset: usize, // Current byte read offset; always <= `encoded.len()`, advances only after a full fixed-width read succeeds.
}

impl<'a> Cursor<'a> {
    pub const fn new(encoded: &'a [u8]) -> Self {
        Self { encoded, offset: 0 }
    }

    #[inline]
    pub fn remaining(&self) -> usize {
        self.encoded.len().saturating_sub(self.offset)
    }

    #[inline]
    pub fn take(&mut self, byte_count: usize) -> Result<&'a [u8], Truncated> {
        let end_offset = self.offset.checked_add(byte_count).ok_or(Truncated)?;
        let encoded_bytes = self.encoded.get(self.offset..end_offset).ok_or(Truncated)?;
        self.offset = end_offset;
        Ok(encoded_bytes)
    }

    #[inline]
    pub fn array<const BYTE_COUNT: usize>(&mut self) -> Result<[u8; BYTE_COUNT], Truncated> {
        self.take(BYTE_COUNT)?.try_into().map_err(|_| Truncated)
    }

    #[inline]
    pub fn byte(&mut self) -> Result<u8, Truncated> {
        let &byte = self.encoded.get(self.offset).ok_or(Truncated)?;
        self.offset += 1;
        Ok(byte)
    }

    #[inline]
    pub fn u32(&mut self) -> Result<u32, Truncated> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    #[inline]
    pub fn u16(&mut self) -> Result<u16, Truncated> {
        Ok(u16::from_le_bytes(self.array()?))
    }

    #[inline]
    pub fn u64(&mut self) -> Result<u64, Truncated> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    #[inline]
    pub fn u128(&mut self) -> Result<u128, Truncated> {
        Ok(u128::from_le_bytes(self.array()?))
    }

    #[inline]
    pub fn i32(&mut self) -> Result<i32, Truncated> {
        Ok(i32::from_le_bytes(self.array()?))
    }

    #[inline]
    pub fn i64(&mut self) -> Result<i64, Truncated> {
        Ok(i64::from_le_bytes(self.array()?))
    }

    #[inline]
    pub fn i128(&mut self) -> Result<i128, Truncated> {
        Ok(i128::from_le_bytes(self.array()?))
    }

    /// Reads a count and checks it against the remaining encoded bytes.
    ///
    /// Pass the minimum encoded width of one element. This consumes the count
    /// even when the check finds too few bytes for the elements.
    ///
    /// # Panics
    ///
    /// Panics if the count can be read and `minimum_element_byte_count` is zero.
    #[inline]
    pub fn counted(&mut self, minimum_element_byte_count: usize) -> Result<usize, Truncated> {
        let element_count = self.u32()? as usize;
        // Divide remaining bytes instead of multiplying `element_count` so an
        // untrusted count cannot overflow before the bounds check.
        if element_count > self.remaining() / minimum_element_byte_count {
            return Err(Truncated);
        }
        Ok(element_count)
    }

    // Reads a 64-bit wire length and narrows to `usize`, reporting
    // `LengthOverflow` on 32-bit targets rather than truncating.
    #[inline]
    pub fn length(&mut self) -> Result<usize, TakeError> {
        let encoded_length = self.u64().map_err(|_| TakeError::Truncated)?;
        usize::try_from(encoded_length).map_err(|_| TakeError::LengthOverflow)
    }
}

#[macro_export]
macro_rules! take_error_from_adapter {
    ($error:ty) => {
        impl From<$crate::cursor::TakeError> for $error {
            fn from(error: $crate::cursor::TakeError) -> Self {
                match error {
                    $crate::cursor::TakeError::Truncated => Self::Truncated,
                    $crate::cursor::TakeError::LengthOverflow => Self::LengthOverflow,
                }
            }
        }
    };
}

#[macro_export]
macro_rules! truncated_from_adapter {
    ($error:ty) => {
        impl From<$crate::cursor::Truncated> for $error {
            fn from(_: $crate::cursor::Truncated) -> Self {
                Self::Truncated
            }
        }
    };
    ($error:ty => $variant:expr) => {
        impl From<$crate::cursor::Truncated> for $error {
            fn from(_: $crate::cursor::Truncated) -> Self {
                $variant
            }
        }
    };
}
