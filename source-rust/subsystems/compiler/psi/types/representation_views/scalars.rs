// Scalar type pairs that can share storage, their bit-reinterpretation helpers, and compatibility predicates.

use semantic_vocabulary::{
    IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, ScalarType,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScalarRepresentationViewPair {
    FloatBits {
        format: IeeeFloatFormat,
        integer: IntegerType,
    },
    BitsFloat {
        integer: IntegerType,
        format: IeeeFloatFormat,
    },
    BooleanByte {
        integer: IntegerType,
    },
    ByteBoolean {
        integer: IntegerType,
    },
}

impl ScalarRepresentationViewPair {
    pub const fn classify(source: ScalarType, target: ScalarType) -> Option<Self> {
        match (source, target) {
            (ScalarType::IeeeFloat(format), ScalarType::Integer(integer))
                if !integer.is_address()
                    && matches!(integer.bits(), Some(bits) if bits == format_bits(format)) =>
            {
                Some(Self::FloatBits { format, integer })
            }
            (ScalarType::Integer(integer), ScalarType::IeeeFloat(format))
                if !integer.is_address()
                    && matches!(integer.bits(), Some(bits) if bits == format_bits(format)) =>
            {
                Some(Self::BitsFloat { integer, format })
            }
            (
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ScalarType::Integer(integer),
            ) if !integer.is_address()
                && matches!(integer.bits(), Some(ScalarType::BOOLEAN_STORAGE_BITS)) =>
            {
                Some(Self::BooleanByte { integer })
            }
            (
                ScalarType::Integer(integer),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ) if !integer.is_address()
                && matches!(integer.bits(), Some(ScalarType::BOOLEAN_STORAGE_BITS)) =>
            {
                Some(Self::ByteBoolean { integer })
            }
            _ => None,
        }
    }

    // Reading a byte as truth can lose its original bits. Keep reference
    // admission separate from observing an already checked value.
    pub const fn requires_landing(self) -> bool {
        matches!(self, Self::ByteBoolean { .. })
    }

    pub fn view(self, value: ScalarViewValue) -> Option<ScalarViewValue> {
        match (self, value) {
            (Self::FloatBits { format, integer }, ScalarViewValue::IeeeFloat(float))
                if float.format() == format
                    && !integer.is_address()
                    && integer.bits() == Some(format_bits(format)) =>
            {
                let bits = match float {
                    IeeeFloatValue::Binary32(bits) => u64::from(bits),
                    IeeeFloatValue::Binary64(bits) => bits,
                };
                Some(ScalarViewValue::Integer(integer_from_bits(integer, bits)?))
            }
            (Self::BitsFloat { integer, format }, ScalarViewValue::Integer(value))
                if !integer.is_address() && integer.bits() == Some(format_bits(format)) =>
            {
                let bits = integer_bits(integer, value)?;
                Some(ScalarViewValue::IeeeFloat(match format {
                    IeeeFloatFormat::Binary32 => {
                        IeeeFloatValue::Binary32(u32::try_from(bits).ok()?)
                    }
                    IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(bits),
                }))
            }
            (
                Self::BooleanByte { integer },
                ScalarViewValue::BooleanBits(value, semantic_vocabulary::BooleanWidth::BYTE),
            ) if !integer.is_address()
                && integer.bits() == Some(ScalarType::BOOLEAN_STORAGE_BITS) =>
            {
                Some(ScalarViewValue::Integer(integer_from_bits(
                    integer,
                    u64::from(value),
                )?))
            }
            (Self::ByteBoolean { integer }, ScalarViewValue::Integer(value))
                if !integer.is_address()
                    && integer.bits() == Some(ScalarType::BOOLEAN_STORAGE_BITS) =>
            {
                Some(ScalarViewValue::BooleanBits(
                    integer_bits(integer, value)? != 0,
                    semantic_vocabulary::BooleanWidth::BYTE,
                ))
            }
            _ => None,
        }
    }

    /// A replacement through a byte view must retain the requested bits
    /// when the backing scalar is encoded again.
    pub fn view_exact(self, value: ScalarViewValue) -> Option<ScalarViewValue> {
        let viewed = self.view(value)?;
        if let (
            Self::ByteBoolean { integer },
            ScalarViewValue::BooleanBits(truth, semantic_vocabulary::BooleanWidth::BYTE),
        ) = (self, viewed)
            && value != ScalarViewValue::Integer(integer_from_bits(integer, u64::from(truth))?)
        {
            return None;
        }
        Some(viewed)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarViewValue {
    BooleanBits(bool, semantic_vocabulary::BooleanWidth),
    Integer(IntegerValue),
    IeeeFloat(IeeeFloatValue),
}

const fn format_bits(format: IeeeFloatFormat) -> u16 {
    match format {
        IeeeFloatFormat::Binary32 => 32,
        IeeeFloatFormat::Binary64 => 64,
    }
}

fn integer_bits(integer: IntegerType, value: IntegerValue) -> Option<u64> {
    let width = integer.bits()?;
    if !integer.admits(value) || width == 0 || width > 64 {
        return None;
    }
    let mask = if width == 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    };
    Some(match value {
        IntegerValue::Signed(value) => (value as u64) & mask,
        IntegerValue::Unsigned(value) => u64::try_from(value).ok()? & mask,
    })
}

fn integer_from_bits(integer: IntegerType, bits: u64) -> Option<IntegerValue> {
    let width = u32::from(integer.bits()?);
    if width == 0 || width > 64 {
        return None;
    }
    Some(match integer.sign() {
        IntegerSign::Unsigned => {
            let mask = if width == 64 {
                u64::MAX
            } else {
                (1u64 << width) - 1
            };
            IntegerValue::Unsigned(u128::from(bits & mask))
        }
        IntegerSign::Signed => {
            // Left-align the value's sign bit into bit 63, then arithmetic-shift back to sign-extend.
            let shift = 64 - width;
            IntegerValue::Signed(i128::from(((bits << shift) as i64) >> shift))
        }
    })
}

pub const fn reference_storage_byte_width(stored: ScalarType) -> Option<u8> {
    match stored {
        ScalarType::Integer(integer) => {
            if integer.is_address() {
                return None;
            }
            let Some(bits) = integer.bits() else {
                return None;
            };
            if bits > 0 && bits <= 128 && bits % 8 == 0 {
                Some((bits / 8) as u8)
            } else {
                None
            }
        }
        ScalarType::Callable(_) => Some(8),
        ScalarType::UnsizedBoolean => None,
        ScalarType::BooleanBits(width) => {
            if width.bits() > 0 && width.bits() <= 128 {
                Some(width.bytes() as u8)
            } else {
                None
            }
        }
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => Some(4),
        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => Some(8),
    }
}

pub fn reference_storage_view_is_compatible(stored: ScalarType, logical: ScalarType) -> bool {
    if reference_storage_byte_width(stored).is_none() {
        return false;
    }
    if stored == logical {
        return true;
    }
    if let (ScalarType::Integer(stored), ScalarType::Integer(logical)) = (stored, logical) {
        // Equal-width non-address integers up to 64 bits can reinterpret bits across signs;
        // widening requires every stored value to fit in `logical` (signed->unsigned never fits,
        // and unsigned->signed needs at least one extra bit for the sign).
        if !stored.is_address()
            && !logical.is_address()
            && stored.bits() == logical.bits()
            && stored.bits().is_some_and(|bits| bits <= 64)
        {
            return true;
        }
        if logical.is_address() || logical.bits() < stored.bits() {
            return false;
        }
        return match (stored.sign(), logical.sign()) {
            (IntegerSign::Signed, IntegerSign::Unsigned) => false,
            (IntegerSign::Unsigned, IntegerSign::Signed) => logical.bits() > stored.bits(),
            (IntegerSign::Signed, IntegerSign::Signed)
            | (IntegerSign::Unsigned, IntegerSign::Unsigned) => true,
        };
    }
    ScalarRepresentationViewPair::classify(stored, logical).is_some()
}

pub fn scalar_reference_view_is_total(source: ScalarType, target: ScalarType) -> bool {
    if source == target {
        return true;
    }
    if let (ScalarType::Integer(source), ScalarType::Integer(target)) = (source, target) {
        return !source.is_address()
            && !target.is_address()
            && source.bits() == target.bits()
            && source.bits().is_some_and(|bits| bits <= 64);
    }
    ScalarRepresentationViewPair::classify(source, target)
        .is_some_and(|pair| !pair.requires_landing())
}

pub fn scalar_reference_view_value(
    source: ScalarType,
    target: ScalarType,
    value: ScalarViewValue,
) -> Option<ScalarViewValue> {
    if source == target {
        return match (source, value) {
            (
                ScalarType::BooleanBits(expected_width),
                ScalarViewValue::BooleanBits(_, actual_width),
            ) if expected_width == actual_width => Some(value),
            (ScalarType::Integer(integer), ScalarViewValue::Integer(value))
                if integer.admits(value) =>
            {
                Some(ScalarViewValue::Integer(value))
            }
            (ScalarType::IeeeFloat(format), ScalarViewValue::IeeeFloat(value))
                if value.format() == format =>
            {
                Some(ScalarViewValue::IeeeFloat(value))
            }
            _ => None,
        };
    }
    if let (ScalarType::Integer(source), ScalarType::Integer(target)) = (source, target) {
        if source.is_address()
            || target.is_address()
            || source.bits() != target.bits()
            || !source.bits().is_some_and(|bits| bits <= 64)
        {
            return None;
        }
        let ScalarViewValue::Integer(value) = value else {
            return None;
        };
        return Some(ScalarViewValue::Integer(integer_from_bits(
            target,
            integer_bits(source, value)?,
        )?));
    }
    let pair = ScalarRepresentationViewPair::classify(source, target)?;
    if pair.requires_landing() {
        return None;
    }
    pair.view(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boolean_views_read_every_signed_and_unsigned_byte() {
        for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
            let integer = IntegerType::new(sign, 8).unwrap();
            let byte = ScalarType::Integer(integer);
            let boolean = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
            let read = ScalarRepresentationViewPair::classify(byte, boolean).unwrap();
            let write = ScalarRepresentationViewPair::classify(boolean, byte).unwrap();
            for bits in u8::MIN..=u8::MAX {
                let input = match sign {
                    IntegerSign::Unsigned => IntegerValue::Unsigned(u128::from(bits)),
                    IntegerSign::Signed => IntegerValue::Signed(i128::from(bits as i8)),
                };
                let value = ScalarViewValue::Integer(input);
                let observed = read.view(value).expect("valid byte");
                assert_eq!(
                    observed,
                    ScalarViewValue::BooleanBits(
                        bits != 0,
                        semantic_vocabulary::BooleanWidth::BYTE
                    )
                );
                assert_eq!(read.view_exact(value), (bits <= 1).then_some(observed));
                let assigned = IntegerValue::for_sign(sign, i128::from(bits != 0)).unwrap();
                assert_eq!(
                    write.view(observed),
                    Some(ScalarViewValue::Integer(assigned))
                );
            }
            let invalid = match sign {
                IntegerSign::Unsigned => IntegerValue::Unsigned(256),
                IntegerSign::Signed => IntegerValue::Signed(-129),
            };
            assert_eq!(read.view(ScalarViewValue::Integer(invalid)), None);
            assert!(read.requires_landing());
            assert!(!scalar_reference_view_is_total(byte, boolean));
        }
    }

    #[test]
    fn sized_boolean_identity_views_and_malformed_view_pairs_behave_soundly() {
        for bits in [1u64, 8, 16, 32, 64] {
            let width = semantic_vocabulary::BooleanWidth::new(bits).unwrap();
            let bool_type = ScalarType::boolean_storage_type(bits).unwrap();
            assert!(scalar_reference_view_is_total(bool_type, bool_type));
            assert_eq!(
                scalar_reference_view_value(
                    bool_type,
                    bool_type,
                    ScalarViewValue::BooleanBits(true, width)
                ),
                Some(ScalarViewValue::BooleanBits(true, width))
            );
            assert_eq!(
                scalar_reference_view_value(
                    bool_type,
                    bool_type,
                    ScalarViewValue::BooleanBits(false, width)
                ),
                Some(ScalarViewValue::BooleanBits(false, width))
            );
            let mismatched_width =
                semantic_vocabulary::BooleanWidth::new(if bits == 8 { 16 } else { 8 }).unwrap();
            assert_eq!(
                scalar_reference_view_value(
                    bool_type,
                    bool_type,
                    ScalarViewValue::BooleanBits(true, mismatched_width)
                ),
                None
            );
        }

        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u16_type = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let f32_val = ScalarViewValue::IeeeFloat(IeeeFloatValue::Binary32(0x3f80_0000));
        assert_eq!(
            ScalarRepresentationViewPair::FloatBits {
                format: IeeeFloatFormat::Binary32,
                integer: u8_type,
            }
            .view(f32_val),
            None
        );
        assert_eq!(
            ScalarRepresentationViewPair::BitsFloat {
                integer: u8_type,
                format: IeeeFloatFormat::Binary32,
            }
            .view(ScalarViewValue::Integer(IntegerValue::Unsigned(1))),
            None
        );
        assert_eq!(
            ScalarRepresentationViewPair::BitsFloat {
                integer: u64_type,
                format: IeeeFloatFormat::Binary32,
            }
            .view(ScalarViewValue::Integer(IntegerValue::Unsigned(1))),
            None
        );
        assert_eq!(
            ScalarRepresentationViewPair::BooleanByte { integer: u16_type }.view(
                ScalarViewValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE)
            ),
            None
        );
    }
}
