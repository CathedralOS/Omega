//! Function-local indices into the selected instruction payload columns.
use crate::SelectedImageAddressReference;
use arena::{IdTable, NumericId};
use optimization_core::AcceptedObligationFactIdentity;

macro_rules! payload_handle {
    ($name:ident) => {
        #[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(u32);

        impl NumericId for $name {
            fn new(raw: u64) -> Option<Self> {
                u32::try_from(raw).ok().filter(|raw| *raw != 0).map(Self)
            }

            fn get(self) -> u64 {
                u64::from(self.0)
            }
        }
    };
}

payload_handle!(ExactFactHandle);
payload_handle!(AccessorContractHandle);

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SelectedPayloads {
    pub exact_facts: IdTable<ExactFactHandle, AcceptedObligationFactIdentity>,
    image_addresses: arena::InlineProbeTable<SelectedImageAddressReference>,
    pub accessor_contracts: IdTable<AccessorContractHandle, [u8; 32]>,
}

/// Effect classification runs on a kind alone, so retain the literal bit.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct ImageAddressHandle(u32);

impl ImageAddressHandle {
    const LITERAL: u32 = 1 << 31;

    pub const fn is_byte_literal(self) -> bool {
        self.0 & Self::LITERAL != 0
    }
}

fn is_literal(reference: SelectedImageAddressReference) -> bool {
    use SelectedImageAddressReference as Image;
    match reference {
        Image::ByteLiteral { .. } | Image::InlinedByteLiteral { .. } => true,
        Image::PrivateFunction { .. }
        | Image::NativeCodeLayout { .. }
        | Image::RetainedEntryStorageStart
        | Image::MachineDescriptor { .. } => false,
    }
}

impl SelectedPayloads {
    pub fn push_image(&mut self, reference: SelectedImageAddressReference) -> ImageAddressHandle {
        // Pure-address elimination compares kinds directly. Repeated references
        // must keep the same identity even when emitted at different sites.
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut hasher = DefaultHasher::new();
        reference.hash(&mut hasher);
        let (index, _) = self.image_addresses.insert_or_get_index(
            hasher.finish(),
            |existing| *existing == reference,
            || reference,
        );
        let row = u32::try_from(index).expect("selected image index fits u32");
        assert!(row < ImageAddressHandle::LITERAL);
        ImageAddressHandle(if is_literal(reference) {
            row | ImageAddressHandle::LITERAL
        } else {
            row
        })
    }

    pub fn image(&self, handle: ImageAddressHandle) -> Option<SelectedImageAddressReference> {
        let row = (handle.0 & !ImageAddressHandle::LITERAL) as usize;
        self.image_addresses
            .get_by_index(row)
            .copied()
            .filter(|reference| is_literal(*reference) == handle.is_byte_literal())
    }
}
