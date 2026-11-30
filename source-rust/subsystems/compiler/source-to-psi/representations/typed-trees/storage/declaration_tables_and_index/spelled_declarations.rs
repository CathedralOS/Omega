use arena::Arena;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

#[derive(Clone, Default)]
pub(crate) struct DeclarationStorageIdentity(Arc<()>);

impl PartialEq for DeclarationStorageIdentity {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for DeclarationStorageIdentity {}

#[derive(Clone)]
pub struct SpelledDeclarationTable<T> {
    arena: arena::RootedArena<T>,
    identity: DeclarationStorageIdentity,
}

impl<T: Default> Default for SpelledDeclarationTable<T> {
    fn default() -> Self {
        Arena::default().into()
    }
}
impl<T> From<Arena<T>> for SpelledDeclarationTable<T> {
    fn from(arena: Arena<T>) -> Self {
        Self::from(arena::RootedArena::from(arena))
    }
}
impl<T> From<arena::RootedArena<T>> for SpelledDeclarationTable<T> {
    fn from(arena: arena::RootedArena<T>) -> Self {
        Self {
            arena,
            identity: DeclarationStorageIdentity::default(),
        }
    }
}
impl<T> Deref for SpelledDeclarationTable<T> {
    type Target = arena::RootedArena<T>;
    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}
impl<T> DerefMut for SpelledDeclarationTable<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.identity = DeclarationStorageIdentity::default();
        &mut self.arena
    }
}
impl<T> SpelledDeclarationTable<T> {
    pub(crate) fn storage_identity(&self) -> DeclarationStorageIdentity {
        self.identity.clone()
    }
}
impl<T: PartialEq> PartialEq for SpelledDeclarationTable<T> {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}
impl<T: Eq> Eq for SpelledDeclarationTable<T> {}
impl<T: std::fmt::Debug> std::fmt::Debug for SpelledDeclarationTable<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl<T: record_storage::Record> record_storage::Record for SpelledDeclarationTable<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.arena, output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let identity_allocation =
            record_storage::shared_allocation_bytes(std::alloc::Layout::new::<()>())
                .ok_or_else(|| input.error("declaration storage identity allocation overflow"))?;
        input.allocate(identity_allocation)?;
        <arena::RootedArena<T> as record_storage::Record>::read(input).map(Self::from)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use record_storage::{RecordLimits, decode, encode, shared_allocation_bytes};
    use std::alloc::Layout;

    #[test]
    fn record_recovery_charges_rooted_storage_and_its_fresh_identity() {
        let original = SpelledDeclarationTable::<u32>::default();
        let limits = RecordLimits::default();
        let bytes = encode(&original, limits).unwrap();
        assert_eq!(bytes, encode(&Arena::<u32>::new(), limits).unwrap());
        let identity = shared_allocation_bytes(Layout::new::<()>()).unwrap();
        let rooted = shared_allocation_bytes(Layout::new::<u32>()).unwrap()
            + shared_allocation_bytes(Layout::new::<Vec<u32>>()).unwrap()
            + std::mem::size_of::<Arc<Vec<u32>>>();
        assert!(
            decode::<arena::RootedArena<u32>>(
                &bytes,
                RecordLimits {
                    allocation: rooted,
                    ..limits
                }
            )
            .is_ok()
        );
        for allocation in [identity, rooted, rooted + identity - 1] {
            assert!(
                decode::<SpelledDeclarationTable<u32>>(
                    &bytes,
                    RecordLimits {
                        allocation,
                        ..limits
                    }
                )
                .is_err()
            );
        }
        let recovered: SpelledDeclarationTable<u32> = decode(
            &bytes,
            RecordLimits {
                allocation: rooted + identity,
                ..limits
            },
        )
        .unwrap();
        assert_eq!(recovered, original);
        assert!(recovered.storage_identity() != original.storage_identity());
    }
}
