// Abstracts provider byte buffers over interpreter-owned `Vec<u8>` and host-shared `TerminalProviderBacking` handles with one-shot retirement.

use crate::TerminalEffectRejection;
use std::ops::{Deref, DerefMut};
use std::sync::{Arc, Mutex, MutexGuard};

#[derive(Debug)]
pub(crate) enum ProviderBytes {
    Owned(Vec<u8>),
    Host(TerminalProviderBacking),
}

pub(crate) enum ProviderBytesGuard<'a> {
    Owned(&'a mut [u8]),
    Host(ProviderBackingGuard<'a>),
}

pub(crate) enum ProviderBytesRead<'a> {
    Owned(&'a [u8]),
    Host(ProviderBackingGuard<'a>),
}

impl ProviderBytes {
    pub(crate) fn take(&mut self) -> Result<Vec<u8>, TerminalEffectRejection> {
        match self {
            Self::Owned(bytes) => Ok(std::mem::take(bytes)),
            Self::Host(backing) => backing.retire(),
        }
    }

    pub(crate) fn read(&self) -> Result<ProviderBytesRead<'_>, TerminalEffectRejection> {
        Ok(match self {
            Self::Owned(bytes) => ProviderBytesRead::Owned(bytes),
            Self::Host(backing) => ProviderBytesRead::Host(backing.lock()?),
        })
    }

    pub(crate) fn write(&mut self) -> Result<ProviderBytesGuard<'_>, TerminalEffectRejection> {
        Ok(match self {
            Self::Owned(bytes) => ProviderBytesGuard::Owned(bytes),
            Self::Host(backing) => ProviderBytesGuard::Host(backing.lock()?),
        })
    }
}

impl Deref for ProviderBytesRead<'_> {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Host(guard) => guard,
        }
    }
}

impl Deref for ProviderBytesGuard<'_> {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Host(guard) => guard,
        }
    }
}

impl DerefMut for ProviderBytesGuard<'_> {
    fn deref_mut(&mut self) -> &mut [u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Host(guard) => guard,
        }
    }
}

#[derive(Debug, Clone)]
pub struct TerminalProviderBacking {
    bytes: Arc<Mutex<ProviderBackingState>>,
}

#[derive(Debug)]
struct ProviderBackingState {
    bytes: Vec<u8>,
    retired: bool, // Monotonic: once `retire()` takes `bytes`, every subsequent lock or retire fails closed.
}

impl TerminalProviderBacking {
    pub fn new(bytes: Vec<u8>) -> Self {
        Self {
            bytes: Arc::new(Mutex::new(ProviderBackingState {
                bytes,
                retired: false,
            })),
        }
    }

    pub fn byte_count(&self) -> Result<usize, TerminalEffectRejection> {
        Ok(self.lock()?.len())
    }

    pub fn read_slice(
        &self,
        offset: usize,
        length: usize,
    ) -> Result<Vec<u8>, TerminalEffectRejection> {
        let guard = self.lock()?;
        let end = offset
            .checked_add(length)
            .filter(|&end| end <= guard.len())
            .ok_or_else(|| TerminalEffectRejection::new("provider backing read out of bounds"))?;
        Ok(guard[offset..end].to_vec())
    }

    pub fn write_slice(&self, offset: usize, bytes: &[u8]) -> Result<(), TerminalEffectRejection> {
        let mut guard = self.lock()?;
        let end = offset
            .checked_add(bytes.len())
            .filter(|&end| end <= guard.len())
            .ok_or_else(|| TerminalEffectRejection::new("provider backing write out of bounds"))?;
        guard[offset..end].copy_from_slice(bytes);
        Ok(())
    }

    pub fn retire(&self) -> Result<Vec<u8>, TerminalEffectRejection> {
        let mut state = self
            .bytes
            .lock()
            .map_err(|_| TerminalEffectRejection::new("provider backing lock was poisoned"))?;
        if state.retired {
            return Err(TerminalEffectRejection::new(
                "provider backing was already retired",
            ));
        }
        state.retired = true;
        Ok(std::mem::take(&mut state.bytes))
    }

    pub(crate) fn lock(&self) -> Result<ProviderBackingGuard<'_>, TerminalEffectRejection> {
        let guard = self
            .bytes
            .lock()
            .map_err(|_| TerminalEffectRejection::new("provider backing lock was poisoned"))?;
        if guard.retired {
            return Err(TerminalEffectRejection::new("provider backing was retired"));
        }
        Ok(ProviderBackingGuard { guard })
    }

    pub(crate) fn same_allocation(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.bytes, &other.bytes)
    }
}

pub(crate) struct ProviderBackingGuard<'a> {
    guard: MutexGuard<'a, ProviderBackingState>,
}

impl Deref for ProviderBackingGuard<'_> {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.guard.bytes
    }
}

impl DerefMut for ProviderBackingGuard<'_> {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.guard.bytes
    }
}

#[cfg(test)]
mod tests {
    use super::TerminalProviderBacking;

    #[test]
    fn handles_share_writes_and_retirement() {
        let original = TerminalProviderBacking::new(vec![7, 11, 13]);
        let retained = original.clone();
        assert!(original.same_allocation(&retained));
        retained.lock().unwrap()[1] = 23;
        assert_eq!(&*original.lock().unwrap(), &[7, 23, 13]);
        assert_eq!(original.retire().unwrap(), vec![7, 23, 13]);
        assert!(retained.lock().is_err());
        assert!(retained.retire().is_err());
    }

    #[test]
    fn equal_bytes_are_not_the_same_allocation() {
        let first = TerminalProviderBacking::new(vec![0; 8]);
        let second = TerminalProviderBacking::new(vec![0; 8]);
        assert!(!first.same_allocation(&second));
        first.retire().unwrap();
        assert_eq!(second.lock().unwrap().len(), 8);
    }
}
