pub use language_core::byte_predicates::ByteSequencePredicate;

#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct ByteSequencePredicateSet(u8);

impl ByteSequencePredicateSet {
    pub const EMPTY: Self = Self(0);

    pub fn from_bits(bits: u8) -> Option<Self> {
        (bits & !0x0f == 0).then_some(Self(bits))
    }

    pub const fn bits(self) -> u8 {
        self.0
    }
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub fn insert(&mut self, predicate: ByteSequencePredicate) {
        self.0 |= predicate.mask_bit();
    }

    pub fn predicates(self) -> impl Iterator<Item = ByteSequencePredicate> {
        ByteSequencePredicate::in_mask(self.0)
    }

    pub fn holds_for(self, bytes: &[u8]) -> bool {
        self.predicates()
            .all(|predicate| predicate.holds_for(bytes))
    }

    pub fn holding(bytes: &[u8]) -> Self {
        let mut result = Self::EMPTY;
        for predicate in ByteSequencePredicate::ALL {
            if predicate.holds_for(bytes) {
                result.insert(predicate);
            }
        }
        result
    }

    pub fn implies(self, required: Self) -> bool {
        required
            .predicates()
            .all(|target| self.predicates().any(|source| source.implies(target)))
    }

    pub fn subslice(self) -> Self {
        let mut result = Self::EMPTY;
        for predicate in self.predicates() {
            if predicate.is_subslice_preserving() {
                result.insert(predicate);
            }
        }
        result
    }

    pub fn concatenation(self, right: Self) -> Self {
        let mut result = Self::EMPTY;
        for predicate in ByteSequencePredicate::ALL {
            let mut required = Self::EMPTY;
            required.insert(predicate);
            let established = match predicate {
                ByteSequencePredicate::NonEmpty => {
                    self.implies(required) || right.implies(required)
                }
                _ => {
                    predicate.is_concat_preserving()
                        && self.implies(required)
                        && right.implies(required)
                }
            };
            if established {
                result.insert(predicate);
            }
        }
        result
    }
}

#[cfg(test)]
mod tests;
