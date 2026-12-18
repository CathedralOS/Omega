// Core physical-register vocabulary (`RegisterUnit`, `RegisterView`, `RegisterClass`,
// `RegisterWriteSemantics`, compact `RegisterUnitList`) and digest-encoding helpers.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegisterUnitId(pub u16);

/// Compact list of `RegisterUnitId`s storing up to 6 units inline (16 bytes total,
/// zero heap allocation) and spilling to a boxed slice only for larger sets (such as
/// call clobber lists).
#[derive(Clone)]
pub enum RegisterUnitList {
    Inline { len: u8, units: [RegisterUnitId; 6] },
    // Double-boxed so the `Heap` payload is an 8-byte thin pointer rather than a
    // 16-byte fat slice pointer, keeping the whole enum at 16 bytes with discriminant.
    Heap(Box<Box<[RegisterUnitId]>>),
}

const _: () = assert!(std::mem::size_of::<RegisterUnitList>() == 16);

impl RegisterUnitList {
    pub const fn new() -> Self {
        Self::Inline {
            len: 0,
            units: [RegisterUnitId(0); 6],
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[RegisterUnitId] {
        match self {
            Self::Inline { len, units } => &units[..usize::from(*len)],
            Self::Heap(boxed) => boxed,
        }
    }

    pub fn from_slice(slice: &[RegisterUnitId]) -> Self {
        if slice.len() <= 6 {
            let mut units = [RegisterUnitId(0); 6];
            units[..slice.len()].copy_from_slice(slice);
            Self::Inline {
                len: slice.len() as u8,
                units,
            }
        } else {
            Self::Heap(Box::new(slice.into()))
        }
    }

    /// Collects register units into sorted, deduplicated order without allocating
    /// a `BTreeSet` on the heap for the common case of at most 16 raw inputs.
    pub fn from_sorted_dedup(iter: impl IntoIterator<Item = RegisterUnitId>) -> Self {
        let mut stack = [RegisterUnitId(0); 16];
        let mut len = 0usize;
        let mut overflow: Option<Vec<RegisterUnitId>> = None;
        for unit in iter {
            if let Some(vec) = overflow.as_mut() {
                vec.push(unit);
            } else if len < stack.len() {
                stack[len] = unit;
                len += 1;
            } else {
                let mut vec = Vec::with_capacity(32);
                vec.extend_from_slice(&stack);
                vec.push(unit);
                overflow = Some(vec);
            }
        }
        if let Some(mut vec) = overflow {
            if !vec.is_sorted() {
                vec.sort_unstable();
            }
            vec.dedup();
            Self::from(vec)
        } else {
            let slice = &mut stack[..len];
            if len > 1 {
                if !slice.is_sorted() {
                    slice.sort_unstable();
                }
                let mut write = 1usize;
                for read in 1..len {
                    if slice[read] != slice[write - 1] {
                        if write != read {
                            slice[write] = slice[read];
                        }
                        write += 1;
                    }
                }
                Self::from_slice(&slice[..write])
            } else {
                Self::from_slice(slice)
            }
        }
    }

    pub fn push(&mut self, unit: RegisterUnitId) {
        match self {
            Self::Inline { len, units } if usize::from(*len) < 6 => {
                units[usize::from(*len)] = unit;
                *len += 1;
            }
            _ => {
                let mut vec = self.as_slice().to_vec();
                vec.push(unit);
                *self = Self::from_slice(&vec);
            }
        }
    }

    pub fn clear(&mut self) {
        *self = Self::new();
    }
}

impl Default for RegisterUnitList {
    fn default() -> Self {
        Self::new()
    }
}

impl std::ops::Deref for RegisterUnitList {
    type Target = [RegisterUnitId];

    #[inline]
    fn deref(&self) -> &[RegisterUnitId] {
        self.as_slice()
    }
}

impl AsRef<[RegisterUnitId]> for RegisterUnitList {
    #[inline]
    fn as_ref(&self) -> &[RegisterUnitId] {
        self.as_slice()
    }
}

impl std::borrow::Borrow<[RegisterUnitId]> for RegisterUnitList {
    #[inline]
    fn borrow(&self) -> &[RegisterUnitId] {
        self.as_slice()
    }
}

impl std::fmt::Debug for RegisterUnitList {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl PartialEq for RegisterUnitList {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for RegisterUnitList {}

impl std::hash::Hash for RegisterUnitList {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl PartialEq<[RegisterUnitId]> for RegisterUnitList {
    #[inline]
    fn eq(&self, other: &[RegisterUnitId]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[RegisterUnitId]> for RegisterUnitList {
    #[inline]
    fn eq(&self, other: &&[RegisterUnitId]) -> bool {
        self.as_slice() == *other
    }
}

impl PartialEq<Vec<RegisterUnitId>> for RegisterUnitList {
    #[inline]
    fn eq(&self, other: &Vec<RegisterUnitId>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<const N: usize> PartialEq<[RegisterUnitId; N]> for RegisterUnitList {
    #[inline]
    fn eq(&self, other: &[RegisterUnitId; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl From<&[RegisterUnitId]> for RegisterUnitList {
    #[inline]
    fn from(slice: &[RegisterUnitId]) -> Self {
        Self::from_slice(slice)
    }
}

impl From<Vec<RegisterUnitId>> for RegisterUnitList {
    #[inline]
    fn from(vec: Vec<RegisterUnitId>) -> Self {
        if vec.len() <= 6 {
            Self::from_slice(&vec)
        } else {
            Self::Heap(Box::new(vec.into_boxed_slice()))
        }
    }
}

impl<const N: usize> From<[RegisterUnitId; N]> for RegisterUnitList {
    #[inline]
    fn from(array: [RegisterUnitId; N]) -> Self {
        Self::from_slice(&array)
    }
}

impl FromIterator<RegisterUnitId> for RegisterUnitList {
    fn from_iter<T: IntoIterator<Item = RegisterUnitId>>(iter: T) -> Self {
        let mut inline = [RegisterUnitId(0); 6];
        let mut len = 0usize;
        let mut overflow: Option<Vec<RegisterUnitId>> = None;
        for unit in iter {
            if let Some(vec) = overflow.as_mut() {
                vec.push(unit);
            } else if len < inline.len() {
                inline[len] = unit;
                len += 1;
            } else {
                let mut vec = Vec::with_capacity(12);
                vec.extend_from_slice(&inline);
                vec.push(unit);
                overflow = Some(vec);
            }
        }
        match overflow {
            Some(vec) => Self::Heap(Box::new(vec.into_boxed_slice())),
            None => Self::Inline {
                len: len as u8,
                units: inline,
            },
        }
    }
}

impl<'a> IntoIterator for &'a RegisterUnitList {
    type Item = &'a RegisterUnitId;
    type IntoIter = std::slice::Iter<'a, RegisterUnitId>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegisterViewId(pub u16);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegisterClassId(pub u16);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RegisterUnitKind {
    IntegerLane,
    VectorLane,
    Flags,
    StackPointer,
    InstructionPointer,
    Zero,
    FloatingControl,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterUnit {
    pub id: RegisterUnitId,
    pub name: String,
    pub bits: u16, // Must be non-zero.
    pub kind: RegisterUnitKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisterWriteSemantics {
    ExactView,
    PreservesUnwritten,
    ZeroExtendsParent,
    ZeroExtendsWithinUnit,
    Discards,
    InstructionDefined,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterView {
    pub id: RegisterViewId,
    pub name: String,
    pub class: RegisterClassId,
    pub units: Vec<RegisterUnitId>, // Storage units occupied by a live value in this view.
    pub write_units: Vec<RegisterUnitId>, // Storage units modified by the view's canonical write behavior.
    pub bits: u16,                        // Non-zero and at most the sum of `units`' bit widths.
    pub write_semantics: RegisterWriteSemantics,
    pub allocatable: bool,
}

impl RegisterView {
    pub fn footprints_overlap(&self, other: &RegisterView) -> bool {
        if let ([a_unit], [a_write], [b_unit], [b_write]) = (
            self.units.as_slice(),
            self.write_units.as_slice(),
            other.units.as_slice(),
            other.write_units.as_slice(),
        ) && a_unit == a_write
            && b_unit == b_write
        {
            return a_unit == b_unit;
        }
        let other_has_distinct_writes = other.write_units != other.units;
        let other_contains = |unit: &RegisterUnitId| {
            other.units.contains(unit)
                || (other_has_distinct_writes && other.write_units.contains(unit))
        };
        if self.units.iter().any(other_contains) {
            return true;
        }
        self.write_units != self.units && self.write_units.iter().any(other_contains)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterClass {
    pub id: RegisterClassId,
    pub name: String,
    pub views: Vec<RegisterViewId>,
}

pub trait Sha256RegisterDigest {
    fn byte(&mut self, value: u8);
    fn u64(&mut self, value: u64);
    fn raw(&mut self, bytes: &[u8]);
}

impl Sha256RegisterDigest for wire::crypto::blake3::Hasher {
    fn byte(&mut self, value: u8) {
        self.update(&[value]);
    }

    fn u64(&mut self, value: u64) {
        self.update(&value.to_le_bytes());
    }

    fn raw(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }
}

impl Sha256RegisterDigest for ::wire::digest_encoder::DomainDigestEncoder {
    fn byte(&mut self, value: u8) {
        ::wire::digest_encoder::DomainDigestEncoder::byte(self, value);
    }

    fn u64(&mut self, value: u64) {
        ::wire::digest_encoder::DomainDigestEncoder::u64(self, value);
    }

    fn raw(&mut self, bytes: &[u8]) {
        ::wire::digest_encoder::DomainDigestEncoder::raw(self, bytes);
    }
}

pub fn sha256_length<H: Sha256RegisterDigest + ?Sized>(hasher: &mut H, value: usize) {
    hasher.u64(value as u64);
}

#[cfg(test)]
mod tests {
    use super::{RegisterUnitId, RegisterUnitList};

    #[test]
    fn from_iter_preserves_inline_and_heap_spill_sequences() {
        let empty: RegisterUnitList = std::iter::empty().collect();
        assert_eq!(empty.as_slice(), &[]);

        let inline: RegisterUnitList = (0u16..6).map(RegisterUnitId).collect();
        assert_eq!(
            inline.as_slice(),
            &[
                RegisterUnitId(0),
                RegisterUnitId(1),
                RegisterUnitId(2),
                RegisterUnitId(3),
                RegisterUnitId(4),
                RegisterUnitId(5),
            ]
        );

        let spilled: RegisterUnitList = (0u16..18).map(RegisterUnitId).collect();
        assert_eq!(spilled.len(), 18);
        assert_eq!(spilled[0], RegisterUnitId(0));
        assert_eq!(spilled[17], RegisterUnitId(17));
    }

    #[test]
    fn from_sorted_dedup_handles_single_sorted_and_overflow_inputs() {
        assert_eq!(
            RegisterUnitList::from_sorted_dedup([RegisterUnitId(4)]).as_slice(),
            &[RegisterUnitId(4)]
        );
        assert_eq!(
            RegisterUnitList::from_sorted_dedup([
                RegisterUnitId(1),
                RegisterUnitId(1),
                RegisterUnitId(3),
                RegisterUnitId(5),
                RegisterUnitId(5),
            ])
            .as_slice(),
            &[RegisterUnitId(1), RegisterUnitId(3), RegisterUnitId(5)]
        );
        let many = RegisterUnitList::from_sorted_dedup(
            (0u16..20).rev().chain(0u16..5).map(RegisterUnitId),
        );
        assert_eq!(many.len(), 20);
        assert_eq!(many[0], RegisterUnitId(0));
        assert_eq!(many[19], RegisterUnitId(19));
    }

    #[test]
    fn view_footprints_overlap_covers_single_exact_and_distinct_write_units() {
        use super::{RegisterClassId, RegisterView, RegisterViewId, RegisterWriteSemantics};

        let make_view = |id: u16, units: &[u16], write_units: &[u16]| RegisterView {
            id: RegisterViewId(id),
            name: format!("r{id}"),
            class: RegisterClassId(0),
            units: units.iter().copied().map(RegisterUnitId).collect(),
            write_units: write_units.iter().copied().map(RegisterUnitId).collect(),
            bits: 64,
            write_semantics: RegisterWriteSemantics::ExactView,
            allocatable: true,
        };

        let r0 = make_view(0, &[0], &[0]);
        let r1 = make_view(1, &[1], &[1]);
        let r0_alias = make_view(2, &[0], &[0]);
        assert!(r0.footprints_overlap(&r0_alias));
        assert!(!r0.footprints_overlap(&r1));

        // Distinct write_units (e.g. ZeroExtendsParent): read units are disjoint from r1,
        // but write_units touch unit 1.
        let low32 = make_view(3, &[2], &[2, 1]);
        assert!(low32.footprints_overlap(&r1));
        assert!(r1.footprints_overlap(&low32));
        assert!(!low32.footprints_overlap(&r0));

        // Multi-unit identical read/write views.
        let wide_a = make_view(4, &[4, 5], &[4, 5]);
        let wide_b = make_view(5, &[5, 6], &[5, 6]);
        let wide_c = make_view(6, &[7, 8], &[7, 8]);
        assert!(wide_a.footprints_overlap(&wide_b));
        assert!(!wide_a.footprints_overlap(&wide_c));
    }
}
