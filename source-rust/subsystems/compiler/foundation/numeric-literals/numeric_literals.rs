// Mechanism (Notes Last Updated: 2026-12-17)
//
// We represent canonical integer and floating-point source literals
// (`IntegerLiteral`, `FloatLiteral`) together with their landed carrier metadata
// (`IntegerLanding`, `LandedIntegerType`, `FloatFormat`) and compile-time
// constant results (`EvaluatedConstant`).
//
// `IntegerLiteral` keeps small magnitudes (<= u64::MAX) inline as
// `(magnitude, radix, negative)` so common literals avoid heap allocation,
// retains canonical text for oversized authored literals, and holds `Arc<BigInt>`
// limbs for wide computed constants. `FloatLiteral` preserves its authored
// decimal text so every format read rounds once through `FloatSemantics` without
// double-rounding, while `presented` bit patterns (e.g. NaN payloads or exact
// bit constants) round-trip without re-parsing text.

// Scope Boundary
//
// We own literal representation, canonical spelling, carrier membership queries,
// and record serialization. We do not perform source lexing, type inference, or
// floating-point arithmetic; those live in the frontend lexer/typer and
// `numerics::float_semantics`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod evaluated_constant;
pub use evaluated_constant::EvaluatedConstant;

use numerics::integer_carrier::{FixedInteger, IntegerSign};
use std::borrow::Cow;
use std::sync::Arc;

// The carrier an integer literal lands in: a fixed-width integer of any
// sign and width, or the pointer-width address, which holds the unsigned
// 64-bit range but is not an integer count.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum LandedIntegerType {
    Fixed(FixedInteger),
    Addr,
    Unbounded(IntegerSign),
}

impl LandedIntegerType {
    pub const U8: Self = Self::Fixed(FixedInteger::U8);
    pub const U64: Self = Self::Fixed(FixedInteger::U64);

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "address" => Some(Self::Addr),
            "i" => Some(Self::Unbounded(IntegerSign::Signed)),
            "u" => Some(Self::Unbounded(IntegerSign::Unsigned)),
            _ => FixedInteger::from_decimal_spelling(name).map(Self::Fixed),
        }
    }

    /* The integer whose range and word operations the landed value has. */
    pub fn fixed_value_carrier(self) -> Option<FixedInteger> {
        match self {
            Self::Fixed(carrier) => Some(carrier),
            Self::Addr => Some(FixedInteger::U64),
            Self::Unbounded(_) => None,
        }
    }

    /* `None` when an endpoint exceeds a host integer; see `FixedInteger::bounds_i128`. */
    pub fn bounds(self) -> Option<(i128, i128)> {
        self.fixed_value_carrier()?.bounds_i128()
    }

    /* Membership of a host integer in the landed range, exact at every width. */
    pub fn admits_i128(self, value: i128) -> bool {
        match self {
            Self::Unbounded(IntegerSign::Signed) => true,
            Self::Unbounded(IntegerSign::Unsigned) => value >= 0,
            Self::Addr => value >= 0 && value <= i128::from(u64::MAX),
            Self::Fixed(carrier) => match carrier.bounds_i128() {
                Some((low, high)) => value >= low && value <= high,
                None => carrier.is_signed() || value >= 0,
            },
        }
    }

    /// Whether the exact value belongs to this literal's original carrier.
    pub fn admits(self, value: &bignum::BigInt) -> bool {
        match self {
            Self::Fixed(carrier) => carrier.admits(value),
            Self::Addr => FixedInteger::U64.admits(value),
            Self::Unbounded(IntegerSign::Unsigned) => !value.is_negative(),
            Self::Unbounded(IntegerSign::Signed) => true,
        }
    }

    pub fn bit_width(self) -> Option<u64> {
        self.fixed_value_carrier().map(FixedInteger::width)
    }

    pub fn is_signed(self) -> bool {
        matches!(self, Self::Fixed(carrier) if carrier.is_signed())
            || self == Self::Unbounded(IntegerSign::Signed)
    }

    pub fn name(self) -> String {
        self.to_string()
    }
}

impl std::fmt::Display for LandedIntegerType {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Fixed(carrier) => carrier.fmt(formatter),
            Self::Addr => formatter.write_str("address"),
            Self::Unbounded(IntegerSign::Signed) => formatter.write_str("i"),
            Self::Unbounded(IntegerSign::Unsigned) => formatter.write_str("u"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct IntegerLanding {
    pub landed_type: LandedIntegerType, // Target carrier chosen by suffix or typing context.
    pub domain: numerics::arithmetic::ArithmeticDomain, // Arithmetic policy attached to the landed literal.
}

pub use numerics::intrinsics::FloatFormat;

#[derive(Debug, Clone)]
pub struct FloatLiteral {
    text: Arc<str>, // Canonical decimal spelling without underscores or format suffix (or Debug spelling when `presented` is Some).
    landing: Option<FloatFormat>, // Explicit format suffix or landed format; ignored by `PartialEq` when `presented` is None.
    presented: Option<(FloatFormat, u64)>, // Exact IEEE bit pattern when constructed via `from_bits`; pins `landing` to this format.
}

impl record_storage::Record for FloatLiteral {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.text.write(output)?;
            self.landing.write(output)?;
            self.presented.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let text = Arc::<str>::read(input)?;
            let landing = Option::<FloatFormat>::read(input)?;
            let presented = Option::<(FloatFormat, u64)>::read(input)?;
            if let Some((format, bits)) = presented {
                let literal = Self::from_bits(format, bits)
                    .ok_or_else(|| input.error("floating representation exceeds its format"))?;
                if landing != Some(format) || literal.text != text {
                    return Err(
                        input.error("floating representation differs from its retained literal")
                    );
                }
            } else if !bignum::ExactFloat::accepts_decimal_str(&text) {
                return Err(input.error("invalid decimal floating literal"));
            }
            Ok(Self {
                text,
                landing,
                presented,
            })
        })
    }
}

// Equality compares literal spelling and exact presented bits; `landing` metadata
// is excluded so an unsuffixed literal and its landed form compare equal.
impl PartialEq for FloatLiteral {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text && self.presented == other.presented
    }
}

impl Eq for FloatLiteral {}

impl Default for FloatLiteral {
    fn default() -> Self {
        Self::from_f64(0.0)
    }
}

impl FloatLiteral {
    pub fn new(value: f64) -> Self {
        Self::from_f64(value)
    }

    pub fn parse(source: &str) -> Option<Self> {
        let (body, landing) = strip_float_literal_suffix(source);
        if !body.is_ascii() {
            return None;
        }
        let body = if body.as_bytes().contains(&b'_') {
            let mut stripped = String::with_capacity(body.len());
            for byte in body.bytes() {
                if byte != b'_' {
                    stripped.push(char::from(byte));
                }
            }
            Cow::Owned(stripped)
        } else {
            Cow::Borrowed(body)
        };
        if !bignum::ExactFloat::accepts_decimal_str(&body) {
            return None;
        }
        Some(Self {
            text: Arc::from(body.as_ref()),
            landing,
            presented: None,
        })
    }

    pub fn from_f64(value: f64) -> Self {
        Self {
            text: Arc::from(format!("{value:?}")),
            landing: None,
            presented: None,
        }
    }

    pub fn from_bits(format: FloatFormat, bits: u64) -> Option<Self> {
        let value = format.widen_representation(bits)?;
        let text = match format {
            FloatFormat::F32 => format!("{:?}", f32::from_bits(bits as u32)),
            FloatFormat::F64 => format!("{value:?}"),
        };
        Some(Self {
            text: Arc::from(text),
            landing: Some(format),
            presented: Some((format, bits)),
        })
    }

    pub fn presented_bits(&self) -> Option<(FloatFormat, u64)> {
        self.presented
    }

    pub fn value_f64(&self) -> f64 {
        if let Some((format, bits)) = self.presented {
            return format
                .widen_representation(bits)
                .expect("validated floating representation");
        }
        numerics::float_semantics::FloatSemantics::from_decimal(
            numerics::float_semantics::FloatFormat::BINARY64,
            &self.text,
        )
        .map(|meaning| meaning.to_f64())
        .unwrap_or(0.0)
    }

    pub fn value_f32(&self) -> f32 {
        if let Some((format, bits)) = self.presented {
            return match format {
                FloatFormat::F32 => f32::from_bits(bits as u32),
                FloatFormat::F64 => f64::from_bits(bits) as f32,
            };
        }
        numerics::float_semantics::FloatSemantics::from_decimal(
            numerics::float_semantics::FloatFormat::BINARY32,
            &self.text,
        )
        .map(|meaning| meaning.to_f32())
        .unwrap_or(0.0)
    }

    pub fn value(&self) -> f64 {
        self.value_f64()
    }

    pub fn f32_bits(&self) -> u32 {
        self.value_f32().to_bits()
    }

    pub fn landed_f64(&self) -> f64 {
        if let Some((format, bits)) = self.presented {
            return format
                .widen_representation(bits)
                .expect("validated floating representation");
        }
        match self.landing {
            Some(FloatFormat::F32) => f64::from(self.value_f32()),
            _ => self.value_f64(),
        }
    }

    pub fn with_landing(&self, landing: FloatFormat) -> Self {
        Self {
            text: self.text.clone(),
            landing: Some(self.presented.map_or(landing, |(format, _)| format)),
            presented: self.presented,
        }
    }

    pub fn landing(&self) -> Option<FloatFormat> {
        self.landing
    }

    pub fn negated(&self) -> Self {
        if let Some((format, bits)) = self.presented {
            let sign = match format {
                FloatFormat::F32 => 1u64 << 31,
                FloatFormat::F64 => 1u64 << 63,
            };
            return Self::from_bits(format, bits ^ sign)
                .expect("validated floating representation");
        }
        Self {
            text: negated_float_spelling(&self.text).into(),
            landing: self.landing,
            presented: None,
        }
    }

    pub fn text(&self) -> &str {
        &self.text
    }
}

impl std::fmt::Display for FloatLiteral {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.text)
    }
}

/// Negate only the leading sign. The exponent, digits and any format suffix
/// stay in their authored form until the literal is read at its selected precision.
pub fn negated_float_spelling(spelling: &str) -> String {
    match spelling.strip_prefix('-') {
        Some(magnitude) => magnitude.to_owned(),
        None => format!("-{}", spelling.strip_prefix('+').unwrap_or(spelling)),
    }
}

fn strip_float_literal_suffix(source: &str) -> (&str, Option<FloatFormat>) {
    if let Some(body) = source.strip_suffix("f32") {
        return (body, Some(FloatFormat::F32));
    }
    if let Some(body) = source.strip_suffix("f64") {
        return (body, Some(FloatFormat::F64));
    }
    // The formatter spells infinity as "inf"; its final f belongs to the value.
    match source {
        "inf" | "+inf" | "-inf" => (source, None),
        _ => (source.trim_end_matches(['f', 'F']), None),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum IntegerRadix {
    Binary,
    Octal,
    Decimal,
    Hexadecimal,
}

impl IntegerRadix {
    fn base(self) -> u32 {
        match self {
            Self::Binary => 2,
            Self::Octal => 8,
            Self::Decimal => 10,
            Self::Hexadecimal => 16,
        }
    }

    fn prefix(self) -> &'static str {
        match self {
            Self::Binary => "0b",
            Self::Octal => "0o",
            Self::Decimal => "",
            Self::Hexadecimal => "0x",
        }
    }
}

#[derive(Clone, record_storage::Record)]
pub struct IntegerLiteral {
    representation: IntegerRepresentation,
}

const LANDING_NONE: u8 = 0;
const LANDING_FIXED_UNSIGNED: u8 = 1;
const LANDING_FIXED_SIGNED: u8 = 2;
const LANDING_ADDR: u8 = 3;
const LANDING_UNBOUNDED_UNSIGNED: u8 = 4;
const LANDING_UNBOUNDED_SIGNED: u8 = 5;

#[derive(Clone, record_storage::Record)]
struct WideSmallInteger {
    magnitude: u64,
    radix: IntegerRadix,
    negative: bool,
    landing: IntegerLanding,
}

#[derive(Clone, record_storage::Record)]
struct LargeInteger {
    text: Arc<str>,
    landing: Option<IntegerLanding>,
}

#[derive(Clone, record_storage::Record)]
struct ComputedInteger {
    value: bignum::BigInt,
    landing: Option<IntegerLanding>,
}

#[derive(Clone, record_storage::Record)]
enum IntegerRepresentation {
    /// Compact 16-byte inline representation (24 bytes with enum tag) covering all
    /// literals <= u64::MAX whose optional fixed-width landing fits in `u32`.
    Small {
        magnitude: u64,
        landing_width: u32,
        landing_kind: u8,
        landing_domain: numerics::arithmetic::ArithmeticDomain,
        radix: IntegerRadix,
        negative: bool,
    },
    /// Cold boxed form for <= u64::MAX literals with a synthetic fixed width > u32::MAX.
    WideSmall(Arc<WideSmallInteger>),
    /// Canonical lowercase spelling with optional `-` and radix prefix, no underscores or leading zeros.
    Large(Arc<LargeInteger>),
    /// A computed value wider than the inline magnitude already has exact limbs.
    Computed(Arc<ComputedInteger>),
}

#[inline]
fn encode_compact_landing(
    landing: Option<IntegerLanding>,
) -> Option<(u8, numerics::arithmetic::ArithmeticDomain, u32)> {
    let Some(landing) = landing else {
        return Some((
            LANDING_NONE,
            numerics::arithmetic::ArithmeticDomain::Exact,
            0,
        ));
    };
    let (kind, width) = match landing.landed_type {
        LandedIntegerType::Fixed(carrier) => {
            let width = u32::try_from(carrier.width()).ok()?;
            let kind = if carrier.is_signed() {
                LANDING_FIXED_SIGNED
            } else {
                LANDING_FIXED_UNSIGNED
            };
            (kind, width)
        }
        LandedIntegerType::Addr => (LANDING_ADDR, 0),
        LandedIntegerType::Unbounded(IntegerSign::Unsigned) => (LANDING_UNBOUNDED_UNSIGNED, 0),
        LandedIntegerType::Unbounded(IntegerSign::Signed) => (LANDING_UNBOUNDED_SIGNED, 0),
    };
    Some((kind, landing.domain, width))
}

#[inline]
fn decode_compact_landing(
    kind: u8,
    domain: numerics::arithmetic::ArithmeticDomain,
    width: u32,
) -> Option<IntegerLanding> {
    let landed_type = match kind {
        LANDING_NONE => return None,
        LANDING_FIXED_UNSIGNED => {
            LandedIntegerType::Fixed(FixedInteger::unsigned(u64::from(width)))
        }
        LANDING_FIXED_SIGNED => LandedIntegerType::Fixed(FixedInteger::signed(u64::from(width))),
        LANDING_ADDR => LandedIntegerType::Addr,
        LANDING_UNBOUNDED_UNSIGNED => LandedIntegerType::Unbounded(IntegerSign::Unsigned),
        LANDING_UNBOUNDED_SIGNED => LandedIntegerType::Unbounded(IntegerSign::Signed),
        _ => unreachable!("invalid compact integer landing tag"),
    };
    Some(IntegerLanding {
        landed_type,
        domain,
    })
}

impl IntegerRepresentation {
    #[inline]
    fn small_fields(&self) -> Option<(u64, IntegerRadix, bool)> {
        match self {
            Self::Small {
                magnitude,
                radix,
                negative,
                ..
            } => Some((*magnitude, *radix, *negative)),
            Self::WideSmall(wide) => Some((wide.magnitude, wide.radix, wide.negative)),
            Self::Large(_) | Self::Computed(_) => None,
        }
    }

    #[inline]
    fn small_default(magnitude: u64, radix: IntegerRadix, negative: bool) -> Self {
        Self::Small {
            magnitude,
            landing_width: 0,
            landing_kind: LANDING_NONE,
            landing_domain: numerics::arithmetic::ArithmeticDomain::Exact,
            radix,
            negative,
        }
    }
}

pub struct CanonicalIntegerSpelling<'literal> {
    storage: IntegerSpellingStorage<'literal>,
}

enum IntegerSpellingStorage<'literal> {
    Borrowed(&'literal str),
    Computed(Arc<str>),
    Inline {
        bytes: [u8; 67], // Worst-case inline u64 spelling: `-` (1) + `0b` (2) + 64 binary digits = 67 ASCII bytes.
        start: u8,       // First valid byte index in `bytes` (filled right-to-left).
    },
}

impl CanonicalIntegerSpelling<'_> {
    pub fn as_str(&self) -> &str {
        match &self.storage {
            IntegerSpellingStorage::Borrowed(text) => text,
            IntegerSpellingStorage::Computed(text) => text,
            IntegerSpellingStorage::Inline { bytes, start } => {
                std::str::from_utf8(&bytes[usize::from(*start)..])
                    .expect("canonical integer formatting writes only ASCII")
            }
        }
    }
}

impl std::fmt::Debug for CanonicalIntegerSpelling<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_str(), formatter)
    }
}

impl std::fmt::Display for CanonicalIntegerSpelling<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.as_str())
    }
}

impl std::fmt::Debug for IntegerLiteral {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("IntegerLiteral")
            .field("text", &self.canonical_spelling())
            .field("landing", &self.landing())
            .finish()
    }
}

impl PartialEq for IntegerLiteral {
    fn eq(&self, other: &Self) -> bool {
        if let (Some(left), Some(right)) = (
            self.representation.small_fields(),
            other.representation.small_fields(),
        ) {
            return left == right;
        }
        match (&self.representation, &other.representation) {
            (IntegerRepresentation::Large(left), IntegerRepresentation::Large(right)) => {
                left.text == right.text
            }
            (IntegerRepresentation::Computed(left), IntegerRepresentation::Computed(right)) => {
                left.value == right.value
            }
            (IntegerRepresentation::Computed(computed), IntegerRepresentation::Large(large))
            | (IntegerRepresentation::Large(large), IntegerRepresentation::Computed(computed)) => {
                bignum::BigInt::from_decimal_str(&large.text).as_ref() == Some(&computed.value)
            }
            _ => false,
        }
    }
}

impl Eq for IntegerLiteral {}

impl IntegerLiteral {
    pub fn from_parts(
        negative: bool,
        radix: IntegerRadix,
        digits: &str,
    ) -> Result<Self, &'static str> {
        let base = u64::from(radix.base());
        let mut magnitude = Some(0u64);
        let mut saw_digit = false;
        let mut first_nonzero_offset: Option<usize> = None;
        let mut canonical_digits = 0usize;
        let digit_bytes = digits.as_bytes();
        for (byte_index, &byte) in digit_bytes.iter().enumerate() {
            if byte == b'_' {
                continue;
            }
            let digit = ascii_radix_digit(byte, radix.base()).ok_or("invalid integer literal")?;
            saw_digit = true;
            if first_nonzero_offset.is_none() && byte != b'0' {
                first_nonzero_offset = Some(byte_index);
            }
            if first_nonzero_offset.is_some() {
                canonical_digits += 1;
            }
            magnitude = magnitude.and_then(|value| value.checked_mul(base)?.checked_add(digit));
        }
        if !saw_digit {
            return Err("invalid integer literal");
        }
        if let Some(magnitude) = magnitude {
            return Ok(Self {
                representation: IntegerRepresentation::small_default(
                    magnitude,
                    radix,
                    negative && magnitude != 0,
                ),
            });
        }
        let start_offset = first_nonzero_offset.unwrap_or(digit_bytes.len());
        let mut text =
            String::with_capacity(canonical_digits + radix.prefix().len() + usize::from(negative));
        if negative {
            text.push('-');
        }
        text.push_str(radix.prefix());
        for &byte in &digit_bytes[start_offset..] {
            if byte != b'_' {
                text.push(char::from(byte.to_ascii_lowercase()));
            }
        }
        Ok(Self {
            representation: IntegerRepresentation::Large(Arc::new(LargeInteger {
                text: Arc::from(text),
                landing: None,
            })),
        })
    }

    pub fn from_integer(value: bignum::BigInt) -> Self {
        let representation = match value.magnitude_words() {
            [] | [_] => IntegerRepresentation::small_default(
                value.magnitude_words().first().copied().unwrap_or(0),
                IntegerRadix::Decimal,
                value.is_negative(),
            ),
            _ => IntegerRepresentation::Computed(Arc::new(ComputedInteger {
                value,
                landing: None,
            })),
        };
        Self { representation }
    }

    #[inline]
    pub fn from_value(value: i64) -> Self {
        Self {
            representation: IntegerRepresentation::small_default(
                value.unsigned_abs(),
                IntegerRadix::Decimal,
                value < 0,
            ),
        }
    }

    #[inline]
    pub fn zero() -> Self {
        Self::from_value(0)
    }

    pub fn with_landing(&self, landing: IntegerLanding) -> Self {
        match &self.representation {
            IntegerRepresentation::Small {
                magnitude,
                radix,
                negative,
                ..
            } => {
                if let Some((landing_kind, landing_domain, landing_width)) =
                    encode_compact_landing(Some(landing))
                {
                    Self {
                        representation: IntegerRepresentation::Small {
                            magnitude: *magnitude,
                            landing_width,
                            landing_kind,
                            landing_domain,
                            radix: *radix,
                            negative: *negative,
                        },
                    }
                } else {
                    Self {
                        representation: IntegerRepresentation::WideSmall(Arc::new(
                            WideSmallInteger {
                                magnitude: *magnitude,
                                radix: *radix,
                                negative: *negative,
                                landing,
                            },
                        )),
                    }
                }
            }
            IntegerRepresentation::WideSmall(wide) => {
                if let Some((landing_kind, landing_domain, landing_width)) =
                    encode_compact_landing(Some(landing))
                {
                    Self {
                        representation: IntegerRepresentation::Small {
                            magnitude: wide.magnitude,
                            landing_width,
                            landing_kind,
                            landing_domain,
                            radix: wide.radix,
                            negative: wide.negative,
                        },
                    }
                } else {
                    Self {
                        representation: IntegerRepresentation::WideSmall(Arc::new(
                            WideSmallInteger {
                                magnitude: wide.magnitude,
                                radix: wide.radix,
                                negative: wide.negative,
                                landing,
                            },
                        )),
                    }
                }
            }
            IntegerRepresentation::Computed(computed) => Self {
                representation: IntegerRepresentation::Computed(Arc::new(ComputedInteger {
                    value: computed.value.clone(),
                    landing: Some(landing),
                })),
            },
            IntegerRepresentation::Large(large) => Self {
                representation: IntegerRepresentation::Large(Arc::new(LargeInteger {
                    text: Arc::clone(&large.text),
                    landing: Some(landing),
                })),
            },
        }
    }

    pub fn landing(&self) -> Option<IntegerLanding> {
        match &self.representation {
            IntegerRepresentation::Small {
                landing_kind,
                landing_domain,
                landing_width,
                ..
            } => decode_compact_landing(*landing_kind, *landing_domain, *landing_width),
            IntegerRepresentation::WideSmall(wide) => Some(wide.landing),
            IntegerRepresentation::Computed(computed) => computed.landing,
            IntegerRepresentation::Large(large) => large.landing,
        }
    }

    pub fn is_negative(&self) -> bool {
        match &self.representation {
            IntegerRepresentation::Small { negative, .. } => *negative,
            IntegerRepresentation::WideSmall(wide) => wide.negative,
            IntegerRepresentation::Large(large) => large.text.starts_with('-'),
            IntegerRepresentation::Computed(computed) => computed.value.is_negative(),
        }
    }

    pub fn negated(&self) -> Self {
        match &self.representation {
            IntegerRepresentation::Small {
                magnitude,
                landing_width,
                landing_kind,
                landing_domain,
                radix,
                negative,
            } => Self {
                representation: IntegerRepresentation::Small {
                    magnitude: *magnitude,
                    landing_width: *landing_width,
                    landing_kind: *landing_kind,
                    landing_domain: *landing_domain,
                    radix: *radix,
                    // Decimal zero never carries a negative sign, while non-decimal zero
                    // keeps its sign so `-0x0` preserves spelling identity and round-trips.
                    negative: !(*magnitude == 0 && *radix == IntegerRadix::Decimal) && !negative,
                },
            },
            IntegerRepresentation::WideSmall(wide) => Self {
                representation: IntegerRepresentation::WideSmall(Arc::new(WideSmallInteger {
                    magnitude: wide.magnitude,
                    radix: wide.radix,
                    landing: wide.landing,
                    negative: !(wide.magnitude == 0 && wide.radix == IntegerRadix::Decimal)
                        && !wide.negative,
                })),
            },
            IntegerRepresentation::Computed(computed) => Self {
                representation: IntegerRepresentation::Computed(Arc::new(ComputedInteger {
                    value: computed.value.negate(),
                    landing: computed.landing,
                })),
            },
            IntegerRepresentation::Large(large) => Self {
                representation: IntegerRepresentation::Large(Arc::new(LargeInteger {
                    text: match large.text.strip_prefix('-') {
                        Some(positive) => Arc::from(positive),
                        None => Arc::from(format!("-{}", large.text)),
                    },
                    landing: large.landing,
                })),
            },
        }
    }

    pub fn value_i64(&self) -> Option<i64> {
        let (magnitude, _, negative) = self.representation.small_fields()?;
        if negative {
            i64::try_from(-i128::from(magnitude)).ok()
        } else {
            i64::try_from(magnitude).ok()
        }
    }

    pub fn value_u64(&self) -> Option<u64> {
        let (magnitude, _, negative) = self.representation.small_fields()?;
        (!negative).then_some(magnitude)
    }

    /// Proof literals encode the sign separately from the magnitude.
    pub fn magnitude_u128(&self) -> Option<u128> {
        match &self.representation {
            IntegerRepresentation::Small { magnitude, .. } => Some(u128::from(*magnitude)),
            IntegerRepresentation::WideSmall(wide) => Some(u128::from(wide.magnitude)),
            IntegerRepresentation::Computed(computed) => match computed.value.magnitude_words() {
                [] => Some(0),
                [lo] => Some(u128::from(*lo)),
                [lo, hi] => Some(u128::from(*lo) | (u128::from(*hi) << 64)),
                _ => None,
            },
            IntegerRepresentation::Large(large) => {
                let text = large.text.as_ref();
                let (radix, digits) = split_radix(text.strip_prefix('-').unwrap_or(text));
                u128::from_str_radix(digits, radix).ok()
            }
        }
    }

    pub fn value_bignum(&self) -> Option<bignum::BigInt> {
        match &self.representation {
            IntegerRepresentation::Computed(computed) => Some(computed.value.clone()),
            IntegerRepresentation::Small {
                magnitude,
                negative,
                ..
            } => {
                let magnitude = bignum::BigInt::from_u64(*magnitude);
                Some(if *negative {
                    magnitude.negate()
                } else {
                    magnitude
                })
            }
            IntegerRepresentation::WideSmall(wide) => {
                let magnitude = bignum::BigInt::from_u64(wide.magnitude);
                Some(if wide.negative {
                    magnitude.negate()
                } else {
                    magnitude
                })
            }
            IntegerRepresentation::Large(large) => {
                let text = large.text.as_ref();
                let (negative, unsigned) = text
                    .strip_prefix('-')
                    .map_or((false, text), |digits| (true, digits));
                let (base, digits) = split_radix(unsigned);
                let magnitude = bignum::BigInt::from_str_radix(digits, base)?;
                Some(if negative {
                    magnitude.negate()
                } else {
                    magnitude
                })
            }
        }
    }

    pub fn bits_u64(&self) -> Option<u64> {
        self.value_i64()
            .map(|value| value as u64)
            .or_else(|| self.value_u64())
    }

    pub fn decimal_value_i128(&self) -> Option<i128> {
        match &self.representation {
            IntegerRepresentation::Small {
                magnitude,
                radix: IntegerRadix::Decimal,
                negative,
                ..
            } => Some(if *negative {
                -i128::from(*magnitude)
            } else {
                i128::from(*magnitude)
            }),
            IntegerRepresentation::WideSmall(wide) if wide.radix == IntegerRadix::Decimal => {
                Some(if wide.negative {
                    -i128::from(wide.magnitude)
                } else {
                    i128::from(wide.magnitude)
                })
            }
            IntegerRepresentation::Small { .. } | IntegerRepresentation::WideSmall(_) => None,
            IntegerRepresentation::Large(large) => large.text.parse().ok(),
            IntegerRepresentation::Computed(computed) => computed.value.to_i128(),
        }
    }

    pub fn canonical_spelling(&self) -> CanonicalIntegerSpelling<'_> {
        let storage = match &self.representation {
            IntegerRepresentation::Large(large) => IntegerSpellingStorage::Borrowed(&large.text),
            IntegerRepresentation::Computed(computed) => {
                IntegerSpellingStorage::Computed(Arc::from(computed.value.to_string()))
            }
            IntegerRepresentation::Small { .. } | IntegerRepresentation::WideSmall(_) => {
                let (magnitude, radix, negative) = self
                    .representation
                    .small_fields()
                    .expect("small integer has inline fields");
                let magnitude = &magnitude;
                let radix = &radix;
                let negative = &negative;
                let mut bytes = [0; 67];
                let mut start = bytes.len();
                let mut remaining = *magnitude;
                match radix {
                    IntegerRadix::Decimal => loop {
                        start -= 1;
                        bytes[start] = b'0' + (remaining % 10) as u8;
                        remaining /= 10;
                        if remaining == 0 {
                            break;
                        }
                    },
                    IntegerRadix::Hexadecimal => loop {
                        start -= 1;
                        bytes[start] = b"0123456789abcdef"[(remaining & 0xf) as usize];
                        remaining >>= 4;
                        if remaining == 0 {
                            break;
                        }
                    },
                    IntegerRadix::Binary => loop {
                        start -= 1;
                        bytes[start] = b'0' + (remaining & 1) as u8;
                        remaining >>= 1;
                        if remaining == 0 {
                            break;
                        }
                    },
                    IntegerRadix::Octal => loop {
                        start -= 1;
                        bytes[start] = b'0' + (remaining & 7) as u8;
                        remaining >>= 3;
                        if remaining == 0 {
                            break;
                        }
                    },
                }
                let prefix = radix.prefix().as_bytes();
                start -= prefix.len();
                bytes[start..start + prefix.len()].copy_from_slice(prefix);
                if *negative {
                    start -= 1;
                    bytes[start] = b'-';
                }
                IntegerSpellingStorage::Inline {
                    bytes,
                    start: start as u8,
                }
            }
        };
        CanonicalIntegerSpelling { storage }
    }
}

impl Default for IntegerLiteral {
    fn default() -> Self {
        Self::zero()
    }
}

impl std::fmt::Display for IntegerLiteral {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.canonical_spelling().as_str())
    }
}

#[inline]
fn ascii_radix_digit(byte: u8, base: u32) -> Option<u64> {
    let digit = match byte {
        b'0'..=b'9' => u32::from(byte - b'0'),
        b'a'..=b'f' => u32::from(byte - b'a') + 10,
        b'A'..=b'F' => u32::from(byte - b'A') + 10,
        _ => return None,
    };
    (digit < base).then_some(u64::from(digit))
}

fn split_radix(unsigned: &str) -> (u32, &str) {
    if let Some(digits) = unsigned.strip_prefix("0b") {
        (2, digits)
    } else if let Some(digits) = unsigned.strip_prefix("0o") {
        (8, digits)
    } else if let Some(digits) = unsigned.strip_prefix("0x") {
        (16, digits)
    } else {
        (10, unsigned)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        FixedInteger, FloatFormat, FloatLiteral, IntegerLanding, IntegerLiteral, IntegerRadix,
        LandedIntegerType,
    };

    #[test]
    fn recovered_float_literals_retain_valid_text_and_exact_presentations() {
        use record_storage::{RecordLimits, decode, encode};
        for literal in [
            FloatLiteral::parse("+1.25e-1f32").unwrap(),
            FloatLiteral::from_f64(f64::NEG_INFINITY),
            FloatLiteral::from_bits(FloatFormat::F32, 0xff80_0123).unwrap(),
            FloatLiteral::from_bits(FloatFormat::F64, (-0.0f64).to_bits()).unwrap(),
        ] {
            let bytes = encode(&literal, RecordLimits::default()).unwrap();
            let restored: FloatLiteral = decode(&bytes, RecordLimits::default()).unwrap();
            assert_eq!(restored, literal);
            assert_eq!(restored.landing(), literal.landing());
        }
        for (text, landing, presented) in [
            ("wrong", None, None),
            ("1e+", Some(FloatFormat::F32), None),
            (
                "0.0",
                Some(FloatFormat::F32),
                Some((FloatFormat::F32, 1u64 << 32)),
            ),
            (
                "1.0",
                Some(FloatFormat::F64),
                Some((FloatFormat::F32, 1.0f32.to_bits().into())),
            ),
            (
                "2.0",
                Some(FloatFormat::F64),
                Some((FloatFormat::F64, 1.0f64.to_bits())),
            ),
        ] {
            let fields = (std::sync::Arc::<str>::from(text), landing, presented);
            let bytes = encode(&fields, RecordLimits::default()).unwrap();
            assert!(
                decode::<FloatLiteral>(&bytes, RecordLimits::default()).is_err(),
                "{fields:?}"
            );
        }
    }

    #[test]
    fn formatted_infinities_round_trip_through_literal_text() {
        for value in [1.25, f64::INFINITY, f64::NEG_INFINITY] {
            let text = FloatLiteral::from_f64(value).to_string();
            let parsed = FloatLiteral::parse(&text).unwrap_or_else(|| panic!("cannot read {text}"));
            assert_eq!(parsed.landing(), None);
            assert_eq!(parsed.value_f64().to_bits(), value.to_bits());
        }
    }

    #[test]
    fn negating_an_explicit_positive_sign_preserves_the_magnitude() {
        let negative = FloatLiteral::parse("+1.25e+1f32").unwrap().negated();
        assert_eq!(negative.landing(), Some(FloatFormat::F32));
        assert_eq!(negative.value_f32(), -12.5);
        assert_eq!(negative.value_f64(), -12.5);
        let zero = FloatLiteral::parse("+0.0").unwrap().negated();
        assert_eq!(zero.value_f32().to_bits(), (-0.0_f32).to_bits());
    }

    #[test]
    fn presented_float_bits_survive_wide_storage_and_negation() {
        for (format, bits, wide) in [
            (FloatFormat::F32, 0xff80_0123, 0xfff0_0024_6000_0000),
            (FloatFormat::F32, 0x8000_0000, 0x8000_0000_0000_0000),
            (FloatFormat::F32, 0x0000_0001, 0x36a0_0000_0000_0000),
            (
                FloatFormat::F64,
                0xfff0_0000_0000_0123,
                0xfff0_0000_0000_0123,
            ),
        ] {
            let literal = FloatLiteral::from_bits(format, bits).unwrap();
            assert_eq!(literal.landed_f64().to_bits(), wide);
            assert_eq!(
                format.capture_wide_representation(f64::from_bits(wide)),
                Some(bits)
            );
            assert_eq!(literal.negated().negated(), literal);
            assert_eq!(literal.presented_bits(), Some((format, bits)));
        }
        assert!(FloatLiteral::from_bits(FloatFormat::F32, 0x1_0000_0000).is_none());
        assert_eq!(
            FloatLiteral::from_bits(FloatFormat::F32, 0xff80_0123)
                .unwrap()
                .negated(),
            FloatLiteral::from_bits(FloatFormat::F32, 0x7f80_0123).unwrap(),
        );
        assert!(
            FloatFormat::F32
                .capture_wide_representation(f64::from_bits(0x7ff0_0000_0000_0001))
                .is_none()
        );
        assert_ne!(
            FloatLiteral::from_bits(FloatFormat::F32, 0x7f80_0001),
            FloatLiteral::from_bits(FloatFormat::F32, 0x7f80_0002)
        );
        assert!(
            FloatLiteral::parse("NaNf32")
                .unwrap()
                .presented_bits()
                .is_none()
        );
    }

    #[test]
    fn canonicalization_is_spelling_insensitive_within_a_radix() {
        let plain = IntegerLiteral::from_parts(false, IntegerRadix::Hexadecimal, "FF").unwrap();
        let fancy = IntegerLiteral::from_parts(false, IntegerRadix::Hexadecimal, "0_0fF").unwrap();
        assert_eq!(plain, fancy);
        assert_eq!(plain.canonical_spelling().as_str(), "0xff");
    }

    #[test]
    fn value_i64_matches_the_old_parser_for_in_range_literals() {
        let literal = IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "42").unwrap();
        assert_eq!(literal.value_i64(), Some(42));
        assert_eq!(literal.negated().value_i64(), Some(-42));
        assert_eq!(IntegerLiteral::from_value(-7).value_i64(), Some(-7));
    }

    #[test]
    fn u64_magnitudes_parse_but_do_not_fit_i64() {
        let max = IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "18446744073709551615")
            .unwrap();
        assert_eq!(max.canonical_spelling().as_str(), "18446744073709551615");
        assert_eq!(max.value_i64(), None);
        assert_eq!(max.value_u64(), Some(u64::MAX));
        assert_eq!(max.bits_u64(), Some(u64::MAX));
    }

    #[test]
    fn u64_window_rejects_negatives_and_bits_are_twos_complement() {
        let negative = IntegerLiteral::from_value(-1);
        assert_eq!(negative.value_u64(), None);
        assert_eq!(negative.bits_u64(), Some(u64::MAX));
        let beyond =
            IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "18446744073709551616")
                .unwrap();
        assert_eq!(beyond.value_u64(), None);
        assert_eq!(beyond.bits_u64(), None);
    }

    #[test]
    fn i64_min_is_directly_spellable_via_negation() {
        let magnitude =
            IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "9223372036854775808")
                .unwrap();
        assert_eq!(magnitude.value_i64(), None);
        assert_eq!(magnitude.negated().value_i64(), Some(i64::MIN));
    }

    #[test]
    fn zero_never_carries_a_sign_and_double_negation_round_trips() {
        let zero = IntegerLiteral::from_parts(true, IntegerRadix::Decimal, "000").unwrap();
        assert_eq!(zero.canonical_spelling().as_str(), "0");
        assert_eq!(zero.negated().canonical_spelling().as_str(), "0");
        let five = IntegerLiteral::from_value(5);
        assert_eq!(five.negated().negated(), five);
    }

    #[test]
    fn invalid_digits_reject() {
        assert!(IntegerLiteral::from_parts(false, IntegerRadix::Binary, "102").is_err());
        assert!(IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "___").is_err());
    }

    #[test]
    fn landing_rides_clones_and_negation_but_not_equality() {
        let landing = IntegerLanding {
            landed_type: LandedIntegerType::U64,
            domain: numerics::arithmetic::ArithmeticDomain::Wrapping,
        };
        let anonymous = IntegerLiteral::from_value(5);
        let landed = anonymous.with_landing(landing);
        assert_eq!(anonymous, landed);
        assert_eq!(landed.landing(), Some(landing));
        assert_eq!(landed.clone().landing(), Some(landing));
        assert_eq!(landed.negated().landing(), Some(landing));
        assert_eq!(landed.negated().value_i64(), Some(-5));
        assert_eq!(anonymous.landing(), None);
        assert!(!LandedIntegerType::U64.is_signed());
        assert_eq!(LandedIntegerType::U64.bit_width(), Some(64));
        assert!(LandedIntegerType::Fixed(FixedInteger::signed(8)).is_signed());
    }

    #[test]
    fn computed_wide_integer_survives_storage_with_its_declared_type() {
        use record_storage::{RecordLimits, decode, encode};

        let digits = u128::MAX.to_string();
        let computed =
            IntegerLiteral::from_integer(bignum::BigInt::from_decimal_str(&digits).unwrap());
        let authored = IntegerLiteral::from_parts(false, IntegerRadix::Decimal, &digits).unwrap();
        assert_eq!(computed, authored);
        let landing = IntegerLanding {
            landed_type: LandedIntegerType::Fixed(FixedInteger::unsigned(128)),
            domain: numerics::arithmetic::ArithmeticDomain::Wrapping,
        };
        let computed = computed.with_landing(landing);
        let bytes = encode(&computed, RecordLimits::default()).unwrap();
        let restored: IntegerLiteral = decode(&bytes, RecordLimits::default()).unwrap();
        assert_eq!(restored.landing(), Some(landing));
        assert_eq!(restored.magnitude_u128(), Some(u128::MAX));
        assert_eq!(restored.value_u64(), None);
        assert_eq!(restored.negated(), authored.negated());
        assert_eq!(
            restored.negated().canonical_spelling().as_str(),
            format!("-{digits}")
        );
    }

    #[test]
    fn integer_carrier_names_round_trip_and_bound_their_width() {
        /* Every width is a name; the conventional ones are not special. */
        let carriers = [1, 8, 13, 16, 32, 64, 65]
            .into_iter()
            .flat_map(|width| [FixedInteger::signed(width), FixedInteger::unsigned(width)])
            .map(LandedIntegerType::Fixed)
            .chain([LandedIntegerType::Addr]);
        for carrier in carriers {
            assert_eq!(LandedIntegerType::from_name(&carrier.name()), Some(carrier));
            let modulus = 1i128 << carrier.bit_width().unwrap();
            let expected = if carrier.is_signed() {
                (-(modulus >> 1), (modulus >> 1) - 1)
            } else {
                (0, modulus - 1)
            };
            assert_eq!(carrier.bounds(), Some(expected));
        }
        assert_eq!(LandedIntegerType::Addr.name(), "address");
        assert!(!LandedIntegerType::Addr.is_signed());
        for spelling in ["bool", "f32", "f64", "addr", "usize", "U8", "u0", "i08", ""] {
            assert_eq!(LandedIntegerType::from_name(spelling), None);
        }
    }

    #[test]
    fn float_reads_round_directly_through_executable_semantics() {
        let witness = FloatLiteral::parse("8388609.499999999999999").unwrap();
        assert_eq!(witness.f32_bits(), 0x4b00_0001);

        let landed = FloatLiteral::parse("1.000000059604644775390625f32").unwrap();
        assert_eq!(landed.landing(), Some(FloatFormat::F32));
        assert_eq!(landed.value_f32().to_bits(), 1.0f32.to_bits());
        assert_eq!(landed.landed_f64().to_bits(), f64::from(1.0f32).to_bits());
    }

    #[test]
    fn decimal_consumers_preserve_their_spelling_window() {
        let decimal = IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "255").unwrap();
        let hexadecimal =
            IntegerLiteral::from_parts(false, IntegerRadix::Hexadecimal, "ff").unwrap();
        assert_ne!(decimal, hexadecimal);
        assert_eq!(decimal.value_i64(), hexadecimal.value_i64());
        assert_eq!(decimal.decimal_value_i128(), Some(255));
        assert_eq!(hexadecimal.decimal_value_i128(), None);
        let maximum =
            IntegerLiteral::from_parts(false, IntegerRadix::Decimal, &i128::MAX.to_string())
                .unwrap();
        assert_eq!(maximum.decimal_value_i128(), Some(i128::MAX));
        let beyond = IntegerLiteral::from_parts(
            false,
            IntegerRadix::Decimal,
            "170141183460469231731687303715884105728",
        )
        .unwrap();
        assert_eq!(beyond.decimal_value_i128(), None);
        assert_eq!(beyond.negated().decimal_value_i128(), Some(i128::MIN));
    }

    #[test]
    fn oversized_magnitudes_still_validate_every_digit() {
        for radix in [
            IntegerRadix::Binary,
            IntegerRadix::Octal,
            IntegerRadix::Decimal,
            IntegerRadix::Hexadecimal,
        ] {
            let digits = "1".repeat(1024);
            let literal = IntegerLiteral::from_parts(false, radix, &digits).unwrap();
            assert_eq!(literal.to_string(), format!("{}{digits}", radix.prefix()));
            assert!(literal.value_bignum().is_some());
            assert_eq!(literal.negated().negated(), literal);
            assert!(IntegerLiteral::from_parts(false, radix, &format!("{digits}_z")).is_err());
        }
    }

    #[test]
    fn nondecimal_zero_negation_preserves_spelling_identity() {
        for radix in [
            IntegerRadix::Binary,
            IntegerRadix::Octal,
            IntegerRadix::Hexadecimal,
        ] {
            let positive = IntegerLiteral::from_parts(true, radix, "00_0").unwrap();
            let negative = positive.negated();
            assert!(!positive.is_negative());
            assert!(negative.is_negative());
            assert_eq!(negative.to_string(), format!("-{}0", radix.prefix()));
            assert_eq!(negative.value_i64(), Some(0));
            assert_eq!(negative.value_u64(), None);
            assert_ne!(positive, negative);
            assert_eq!(negative.negated(), positive);
        }
    }

    #[test]
    fn admits_i128_agrees_with_bignum_across_edge_widths_and_values() {
        use numerics::integer_carrier::IntegerSign;
        let carriers = [
            LandedIntegerType::Addr,
            LandedIntegerType::Unbounded(IntegerSign::Signed),
            LandedIntegerType::Unbounded(IntegerSign::Unsigned),
            LandedIntegerType::Fixed(FixedInteger::unsigned(1)),
            LandedIntegerType::Fixed(FixedInteger::signed(1)),
            LandedIntegerType::Fixed(FixedInteger::unsigned(64)),
            LandedIntegerType::Fixed(FixedInteger::signed(64)),
            LandedIntegerType::Fixed(FixedInteger::unsigned(127)),
            LandedIntegerType::Fixed(FixedInteger::signed(128)),
            LandedIntegerType::Fixed(FixedInteger::unsigned(128)),
            LandedIntegerType::Fixed(FixedInteger::signed(129)),
            LandedIntegerType::Fixed(FixedInteger::unsigned(257)),
        ];
        let values = [
            i128::MIN,
            i128::MIN + 1,
            i128::from(i64::MIN),
            -2,
            -1,
            0,
            1,
            2,
            i128::from(i64::MAX),
            i128::from(u64::MAX),
            i128::from(u64::MAX) + 1,
            i128::MAX - 1,
            i128::MAX,
        ];
        for carrier in carriers {
            for value in values {
                assert_eq!(
                    carrier.admits_i128(value),
                    carrier.admits(&bignum::BigInt::from_i128(value)),
                    "carrier={carrier} value={value}"
                );
            }
        }
    }
}
