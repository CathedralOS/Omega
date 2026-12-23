// Compact 24-byte inline-first byte buffer for encoded machine instructions.
// All x86-64 instructions (<= 15 bytes), AArch64 instructions (4 bytes), and
// short multi-instruction call templates stay inline without heap allocation;
// only oversized sequences spill to `Heap(Box<[u8]>)`.

use std::fmt;
use std::ops::{Deref, DerefMut};

/// Encoded instruction bytes stored inline up to [`Self::INLINE_CAP`] bytes
/// (matching `size_of::<Vec<u8>>()` on 64-bit targets) with zero heap
/// allocation for ordinary instructions.
pub enum InstructionBytes {
    Inline {
        len: u8,
        bytes: [u8; Self::INLINE_CAP],
    },
    Heap(Box<[u8]>),
}

const _: () = assert!(std::mem::size_of::<InstructionBytes>() == std::mem::size_of::<Vec<u8>>());

impl InstructionBytes {
    pub const INLINE_CAP: usize = 22;

    #[inline]
    pub const fn empty() -> Self {
        Self::Inline {
            len: 0,
            bytes: [0; Self::INLINE_CAP],
        }
    }

    #[inline]
    pub fn from_slice(source: &[u8]) -> Self {
        if source.len() <= Self::INLINE_CAP {
            let mut bytes = [0; Self::INLINE_CAP];
            bytes[..source.len()].copy_from_slice(source);
            Self::Inline {
                len: source.len() as u8,
                bytes,
            }
        } else {
            Self::Heap(source.into())
        }
    }

    #[inline]
    pub fn from_vec(source: Vec<u8>) -> Self {
        if source.len() <= Self::INLINE_CAP {
            Self::from_slice(&source)
        } else {
            Self::Heap(source.into_boxed_slice())
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        match self {
            Self::Inline { len, bytes } => &bytes[..usize::from(*len)],
            Self::Heap(bytes) => bytes,
        }
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        match self {
            Self::Inline { len, bytes } => &mut bytes[..usize::from(*len)],
            Self::Heap(bytes) => bytes,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match self {
            Self::Inline { len, .. } => usize::from(*len),
            Self::Heap(bytes) => bytes.len(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn clear(&mut self) {
        *self = Self::empty();
    }

    #[inline]
    pub fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len() {
            return;
        }
        match self {
            Self::Inline { len, .. } => {
                *len = new_len as u8;
            }
            Self::Heap(bytes) => {
                let mut vec = std::mem::take(bytes).into_vec();
                vec.truncate(new_len);
                *self = Self::from_vec(vec);
            }
        }
    }

    #[inline]
    pub fn resize(&mut self, new_len: usize, value: u8) {
        let current = self.len();
        if new_len <= current {
            self.truncate(new_len);
            return;
        }
        if new_len <= Self::INLINE_CAP
            && let Self::Inline { len, bytes } = self
        {
            bytes[current..new_len].fill(value);
            *len = new_len as u8;
            return;
        }
        let mut vec = self.to_vec();
        vec.resize(new_len, value);
        *self = Self::from_vec(vec);
    }

    #[inline]
    pub fn push(&mut self, byte: u8) {
        if let Self::Inline { len, bytes } = self {
            let index = usize::from(*len);
            if index < Self::INLINE_CAP {
                bytes[index] = byte;
                *len = (index + 1) as u8;
                return;
            }
        }
        let mut vec = self.to_vec();
        vec.push(byte);
        *self = Self::from_vec(vec);
    }

    #[inline]
    pub fn extend_from_slice(&mut self, extra: &[u8]) {
        if extra.is_empty() {
            return;
        }
        if let Self::Inline { len, bytes } = self {
            let start = usize::from(*len);
            if let Some(end) = start.checked_add(extra.len())
                && end <= Self::INLINE_CAP
            {
                bytes[start..end].copy_from_slice(extra);
                *len = end as u8;
                return;
            }
        }
        let mut vec = Vec::with_capacity(self.len() + extra.len());
        vec.extend_from_slice(self.as_slice());
        vec.extend_from_slice(extra);
        *self = Self::from_vec(vec);
    }

    #[inline]
    pub fn remove(&mut self, index: usize) -> u8 {
        match self {
            Self::Inline { len, bytes } => {
                let active = usize::from(*len);
                let removed = bytes[index];
                bytes.copy_within(index + 1..active, index);
                *len = (active - 1) as u8;
                removed
            }
            Self::Heap(bytes) => {
                let mut vec = std::mem::take(bytes).into_vec();
                let removed = vec.remove(index);
                *self = Self::from_vec(vec);
                removed
            }
        }
    }

    #[inline]
    pub fn drain(&mut self, range: std::ops::Range<usize>) -> std::vec::IntoIter<u8> {
        let mut vec = self.to_vec();
        let drained: Vec<u8> = vec.drain(range).collect();
        *self = Self::from_vec(vec);
        drained.into_iter()
    }

    #[inline]
    pub fn splice<R, I>(&mut self, range: R, replace_with: I)
    where
        R: std::ops::RangeBounds<usize>,
        I: IntoIterator<Item = u8>,
    {
        let mut vec = self.to_vec();
        let _: Vec<u8> = vec.splice(range, replace_with).collect();
        *self = Self::from_vec(vec);
    }

    #[inline]
    pub fn to_vec(&self) -> Vec<u8> {
        self.as_slice().to_vec()
    }
}

impl Default for InstructionBytes {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl Clone for InstructionBytes {
    #[inline]
    fn clone(&self) -> Self {
        match self {
            Self::Inline { len, bytes } => Self::Inline {
                len: *len,
                bytes: *bytes,
            },
            Self::Heap(bytes) => Self::Heap(bytes.clone()),
        }
    }
}

impl Deref for InstructionBytes {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl DerefMut for InstructionBytes {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.as_mut_slice()
    }
}

impl AsRef<[u8]> for InstructionBytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl AsMut<[u8]> for InstructionBytes {
    #[inline]
    fn as_mut(&mut self) -> &mut [u8] {
        self.as_mut_slice()
    }
}

impl fmt::Debug for InstructionBytes {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), formatter)
    }
}

impl PartialEq for InstructionBytes {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for InstructionBytes {}

impl PartialEq<[u8]> for InstructionBytes {
    #[inline]
    fn eq(&self, other: &[u8]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[u8]> for InstructionBytes {
    #[inline]
    fn eq(&self, other: &&[u8]) -> bool {
        self.as_slice() == *other
    }
}

impl<const N: usize> PartialEq<[u8; N]> for InstructionBytes {
    #[inline]
    fn eq(&self, other: &[u8; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<const N: usize> PartialEq<&[u8; N]> for InstructionBytes {
    #[inline]
    fn eq(&self, other: &&[u8; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<Vec<u8>> for InstructionBytes {
    #[inline]
    fn eq(&self, other: &Vec<u8>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<InstructionBytes> for [u8] {
    #[inline]
    fn eq(&self, other: &InstructionBytes) -> bool {
        self == other.as_slice()
    }
}

impl PartialEq<InstructionBytes> for &[u8] {
    #[inline]
    fn eq(&self, other: &InstructionBytes) -> bool {
        *self == other.as_slice()
    }
}

impl<const N: usize> PartialEq<InstructionBytes> for [u8; N] {
    #[inline]
    fn eq(&self, other: &InstructionBytes) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<InstructionBytes> for Vec<u8> {
    #[inline]
    fn eq(&self, other: &InstructionBytes) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl From<Vec<u8>> for InstructionBytes {
    #[inline]
    fn from(value: Vec<u8>) -> Self {
        Self::from_vec(value)
    }
}

impl From<Box<[u8]>> for InstructionBytes {
    #[inline]
    fn from(value: Box<[u8]>) -> Self {
        if value.len() <= Self::INLINE_CAP {
            Self::from_slice(&value)
        } else {
            Self::Heap(value)
        }
    }
}

impl From<&[u8]> for InstructionBytes {
    #[inline]
    fn from(value: &[u8]) -> Self {
        Self::from_slice(value)
    }
}

impl<const N: usize> From<[u8; N]> for InstructionBytes {
    #[inline]
    fn from(value: [u8; N]) -> Self {
        Self::from_slice(&value)
    }
}

impl<const N: usize> From<&[u8; N]> for InstructionBytes {
    #[inline]
    fn from(value: &[u8; N]) -> Self {
        Self::from_slice(value)
    }
}

impl Extend<u8> for InstructionBytes {
    #[inline]
    fn extend<T: IntoIterator<Item = u8>>(&mut self, iter: T) {
        for byte in iter {
            self.push(byte);
        }
    }
}

impl std::iter::FromIterator<u8> for InstructionBytes {
    #[inline]
    fn from_iter<T: IntoIterator<Item = u8>>(iter: T) -> Self {
        let mut out = Self::empty();
        out.extend(iter);
        out
    }
}
