//! Wire encoding/decoding diagnostics and combined decode-and-admit error wrapper.

use chi_admission::ChiAdmissionError;
use std::fmt;

/// Exact reason a `CHI\0` wire encode or decode operation failed closed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiWireErrorKind {
    InputTooLarge,
    UnexpectedEof,
    InvalidMagic,
    UnsupportedVersion,
    NonZeroReservedFlags,
    LimitExceeded,
    InvalidUtf8,
    InvalidBoolTag,
    UnknownTag,
    InvalidReference,
    PostorderViolation,
    TrailingBytes,
    MalformedInputModule,
    CountOverflow,
}

/// Wire codec failure positioned at the exact offending byte offset (or table
/// index when encoding).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiWireError {
    pub kind: ChiWireErrorKind,
    pub offset: usize,
}

impl ChiWireError {
    #[inline]
    pub const fn new(kind: ChiWireErrorKind, offset: usize) -> Self {
        Self { kind, offset }
    }
}

impl fmt::Display for ChiWireError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "chi wire error {:?} at offset {}",
            self.kind, self.offset
        )
    }
}

impl std::error::Error for ChiWireError {}

/// Combined error returned by [`crate::decode_and_admit_chi`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChiDecodeAndAdmitError {
    Wire(ChiWireError),
    Admission(ChiAdmissionError),
}

impl fmt::Display for ChiDecodeAndAdmitError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Wire(error) => write!(formatter, "{error}"),
            Self::Admission(error) => write!(formatter, "{error}"),
        }
    }
}

impl std::error::Error for ChiDecodeAndAdmitError {}

impl From<ChiWireError> for ChiDecodeAndAdmitError {
    fn from(error: ChiWireError) -> Self {
        Self::Wire(error)
    }
}

impl From<ChiAdmissionError> for ChiDecodeAndAdmitError {
    fn from(error: ChiAdmissionError) -> Self {
        Self::Admission(error)
    }
}
