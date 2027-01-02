//! Function-local indices into the selected instruction payload columns.
use crate::SelectedImageAddressReference;
use arena::{IdTable, NumericId};
use optimization_core::AcceptedObligationFactIdentity;

macro_rules! payload_handle {
    ($name:ident) => {
        #[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(u32);

        impl $name {
            pub const fn from_raw(raw: u32) -> Option<Self> {
                if raw == 0 { None } else { Some(Self(raw)) }
            }
        }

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
    /// Compact dense bitset of virtual registers carrying secret scalar provenance.
    /// Empty when a function has no secret values (zero allocation in the common public case).
    pub secret_registers: std::sync::Arc<[u64]>,
    /// AArch64 CPU features proved at function entry via `requires |arm|::cpu_supports(...)`.
    pub entry_aarch64_features: target::Aarch64FeatureSet,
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

    pub fn has_secret_registers(&self) -> bool {
        self.secret_registers.iter().any(|word| *word != 0)
    }

    pub fn is_secret_register(&self, register: crate::VirtualRegisterId) -> bool {
        let bit_index = register.0 as usize;
        let word_index = bit_index >> 6;
        self.secret_registers
            .get(word_index)
            .is_some_and(|word| (word & (1u64 << (bit_index & 63))) != 0)
    }

    pub fn mark_secret_register(&mut self, register: crate::VirtualRegisterId) {
        let bit_index = register.0 as usize;
        let word_index = bit_index >> 6;
        let bit_mask = 1u64 << (bit_index & 63);
        if self
            .secret_registers
            .get(word_index)
            .is_some_and(|word| (word & bit_mask) != 0)
        {
            return;
        }
        if let Some(word) = std::sync::Arc::get_mut(&mut self.secret_registers)
            .and_then(|words| words.get_mut(word_index))
        {
            *word |= bit_mask;
            return;
        }
        let mut words = self.secret_registers.to_vec();
        if words.len() <= word_index {
            words.resize(word_index + 1, 0);
        }
        words[word_index] |= bit_mask;
        self.secret_registers = words.into();
    }

    pub fn remap_secret_registers(
        &mut self,
        remap: impl Fn(crate::VirtualRegisterId) -> Option<crate::VirtualRegisterId>,
    ) {
        if !self.has_secret_registers() {
            return;
        }
        let mut remapped_words: Vec<u64> = Vec::new();
        for (word_index, &word) in self.secret_registers.iter().enumerate() {
            let mut remaining = word;
            while remaining != 0 {
                let bit = remaining.trailing_zeros() as usize;
                remaining &= remaining - 1;
                let old_id = crate::VirtualRegisterId(
                    u32::try_from((word_index << 6) + bit).expect("vreg id fits u32"),
                );
                if let Some(new_id) = remap(old_id) {
                    let new_bit = new_id.0 as usize;
                    let new_word = new_bit >> 6;
                    if remapped_words.len() <= new_word {
                        remapped_words.resize(new_word + 1, 0);
                    }
                    remapped_words[new_word] |= 1u64 << (new_bit & 63);
                }
            }
        }
        while remapped_words.last() == Some(&0) {
            remapped_words.pop();
        }
        self.secret_registers = remapped_words.into();
    }
}
