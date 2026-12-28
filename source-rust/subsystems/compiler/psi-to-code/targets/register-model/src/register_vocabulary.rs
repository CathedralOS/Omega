// Core physical-register vocabulary (`RegisterUnit`, `RegisterView`, `RegisterClass`,
// `RegisterWriteSemantics`) and digest-encoding helpers.

use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegisterUnitId(pub u16);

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
    pub name: Arc<str>,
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
    pub name: Arc<str>,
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
    pub name: Arc<str>,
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
    use super::RegisterUnitId;

    #[test]
    fn view_footprints_overlap_covers_single_exact_and_distinct_write_units() {
        use super::{RegisterClassId, RegisterView, RegisterViewId, RegisterWriteSemantics};

        let make_view = |id: u16, units: &[u16], write_units: &[u16]| RegisterView {
            id: RegisterViewId(id),
            name: format!("r{id}").into(),
            class: RegisterClassId(0),
            units: units.iter().copied().map(RegisterUnitId).collect(),
            write_units: write_units.iter().copied().map(RegisterUnitId).collect(),
            bits: 64,
            write_semantics: RegisterWriteSemantics::ExactView,
            allocatable: true,
        };

        let first_view = make_view(0, &[0], &[0]);
        let second_view = make_view(1, &[1], &[1]);
        let first_view_alias = make_view(2, &[0], &[0]);
        assert!(first_view.footprints_overlap(&first_view_alias));
        assert!(!first_view.footprints_overlap(&second_view));

        // Distinct write_units (e.g. ZeroExtendsParent): read units are disjoint from r1,
        // but write_units touch unit 1.
        let low32 = make_view(3, &[2], &[2, 1]);
        assert!(low32.footprints_overlap(&second_view));
        assert!(second_view.footprints_overlap(&low32));
        assert!(!low32.footprints_overlap(&first_view));

        // Multi-unit identical read/write views.
        let wide_a = make_view(4, &[4, 5], &[4, 5]);
        let wide_b = make_view(5, &[5, 6], &[5, 6]);
        let wide_c = make_view(6, &[7, 8], &[7, 8]);
        assert!(wide_a.footprints_overlap(&wide_b));
        assert!(!wide_a.footprints_overlap(&wide_c));
    }
}
