// We define the three integer carrier families (`Fixed`, `Address`, `Unbounded`)
// in `IntegerType`, compact 128-bit host values (`IntegerValue`), canonical
// signed-magnitude mathematical literals (`IntegerMathLiteral`), and
// arbitrary-precision mathematical expressions (`IntegerMathTerm`). Concrete fixed
// widths run from 1 to `MAXIMUM_FIXED_INTEGER_WIDTH` (4096 bits, matching the
// predicate bit budget and staying below the `0xFFFF` wire sentinel reserved for
// symbolic `WidthParameter` widths). Arithmetic comes in both a compact 128-bit
// host path and an exact `BigInt` (`*_big`) path so widths above 128 bits and
// unbounded integers evaluate without silent narrowing.

// Symbolic `WidthParameter` widths have no concrete bit count here; host-side
// bounds and compact arithmetic return `None`, leaving width-indexed range
// reasoning to `IntegerMathTerm::carrier_minimum`/`carrier_maximum` and the
// lowered-form checker.

// Exact address-offset and fixed-addition tests live in `exact_offsets_tests.rs`.

use crate::proposition::{PropositionError, ScalarTerm, ScalarType};
use crate::{MachineId, ValueId};
use std::cmp::Ordering;

// The sign belongs to the single integer carrier identity in `numerics`.
use numerics::integer_carrier::FixedInteger;
pub use numerics::integer_carrier::IntegerSign;

/// Maximum bit width for concrete fixed-width integers across checking, Psi
/// execution, and native multiword lowering. Matches the predicate bit budget
/// (4096 bits = 64 limbs = 512 bytes) and stays below the `0xFFFF` wire sentinel.
pub const MAXIMUM_FIXED_INTEGER_WIDTH: u16 = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IntegerCarrier {
    Fixed,
    Address,
    Unbounded,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct IntegerType {
    kind: IntegerKind,
}

// Store the sign alongside the width so it fits beside the discriminant even
// for a two-ID symbolic width. An address has no choice of sign.
#[derive(Clone, Copy, PartialEq, Eq)]
enum IntegerKind {
    Fixed(IntegerSign, IntegerWidth),
    Address(u16),
    Unbounded(IntegerSign),
}

// Psi inspection and selection traces render the kind and sign separately.
impl std::fmt::Debug for IntegerType {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut integer = formatter.debug_struct("IntegerType");
        match self.kind {
            IntegerKind::Fixed(_, width) => integer.field(
                "kind",
                &std::fmt::from_fn(|formatter| {
                    formatter.debug_tuple("Fixed").field(&width).finish()
                }),
            ),
            IntegerKind::Address(bits) => integer.field(
                "kind",
                &std::fmt::from_fn(|formatter| {
                    formatter.debug_tuple("Address").field(&bits).finish()
                }),
            ),
            IntegerKind::Unbounded(_) => integer.field("kind", &format_args!("Unbounded")),
        };
        integer.field("sign", &self.sign()).finish()
    }
}

// A value identity is local to its machine. Imported signatures must
// substitute/rebase this coordinate; matching a numeric ValueId alone
// cannot identify another declaration's static width binder.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct WidthParameter {
    pub owner: MachineId, // Owning machine; required because `ValueId` is machine-local.
    pub value: ValueId,   // Static `u64` width binder within `owner`.
}

impl PartialOrd for IntegerType {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IntegerType {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Keep contract table ordering stable when adding integer kinds.
        (self.carrier(), self.sign(), self.width()).cmp(&(
            other.carrier(),
            other.sign(),
            other.width(),
        ))
    }
}

// @Volatile: existing compiler records store `carrier`, `sign`, then optional
// `width` (omitted for `Unbounded`). Keep in sync with `Hash` and wire codecs.
impl record_storage::Record for IntegerType {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.carrier().write(output)?;
            self.sign().write(output)?;
            if let Some(width) = self.width() {
                width.write(output)?;
            }
            Ok(())
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let carrier = IntegerCarrier::read(input)?;
            let sign = IntegerSign::read(input)?;
            Ok(match carrier {
                IntegerCarrier::Unbounded => Self::unbounded(sign),
                IntegerCarrier::Fixed => match IntegerWidth::read(input)? {
                    IntegerWidth::Bits(bits) => Self::new(sign, bits)
                        .map_err(|_| input.error("invalid fixed integer width"))?,
                    IntegerWidth::Parameter(parameter) => Self::parameterized(sign, parameter),
                },
                IntegerCarrier::Address => {
                    let IntegerWidth::Bits(bits) = IntegerWidth::read(input)? else {
                        return Err(input.error("address width must be concrete"));
                    };
                    if sign != IntegerSign::Unsigned {
                        return Err(input.error("address must be unsigned"));
                    }
                    Self::address(bits).map_err(|_| input.error("invalid address width"))?
                }
            })
        })
    }
}

impl std::hash::Hash for IntegerType {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.carrier().hash(state);
        self.sign().hash(state);
        match self.width() {
            // Preserve the hash stream of existing fixed and address types.
            Some(IntegerWidth::Bits(bits)) => bits.hash(state),
            Some(IntegerWidth::Parameter(parameter)) => {
                u16::MAX.hash(state);
                parameter.hash(state);
            }
            None => {}
        }
    }
}

// How many bits an integer type has. A closed fixed width is in
// `1..=MAXIMUM_FIXED_INTEGER_WIDTH` (addresses in `1..=128`). A generic form's
// `u<N>` or `i<N>` carries its rigid `const` parameter `N` (`numeric_values.md`,
// "Integer carrier families"): its bit count is unknown here, so every accessor
// that needs a concrete width returns `None`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IntegerWidth {
    Bits(u16),
    /// The value of the generic form's rigid width parameter.
    Parameter(WidthParameter),
}

impl IntegerWidth {
    /// The width in a canonical identity encoding, passed to `write`. A
    /// closed width is its two little-endian bytes, as it was before a
    /// width could be a parameter. A parameter width is `0xFFFF`, which
    /// no closed width is, then its value's identity.
    pub fn write_identity(self, mut write: impl FnMut(&[u8])) {
        match self {
            Self::Bits(bits) => write(&bits.to_le_bytes()),
            Self::Parameter(parameter) => {
                write(&u16::MAX.to_le_bytes());
                write(&parameter.owner.get().to_le_bytes());
                write(&parameter.value.get().to_le_bytes());
            }
        }
    }
}

macro_rules! exact_arith {
    ($( $(#[$meta:meta])* $name:ident : $op:ident ; )+) => {$(
        $(#[$meta])*
        pub fn $name(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
            self.admits_both(left, right)?;
            let result = self.dispatch_sign(
                left,
                right,
                |left, right| Some(IntegerValue::Unsigned(left.$op(right)?)),
                |left, right| Some(IntegerValue::Signed(left.$op(right)?)),
            )?;
            self.admits(result).then_some(result)
        }
    )+};
}

macro_rules! wrapping_arith {
    ($( $(#[$m:meta])* $name:ident : $op:ident ; )+) => {$(
        $(#[$m])*
        pub fn $name(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
            self.admits_both(left, right)?;
            let width = self.bits()?;
            let mask = bit_width_mask(width)?;
            self.dispatch_sign(
                left,
                right,
                |left, right| Some(IntegerValue::Unsigned(left.$op(right) & mask)),
                |left, right| {
                    let bits = (left as u128).$op(right as u128) & mask;
                    let value = if width == 128 || bits & (1_u128 << (width - 1)) == 0 {
                        bits as i128
                    } else {
                        (bits | !mask) as i128
                    };
                    Some(IntegerValue::Signed(value))
                },
            )
        }
    )+}
}

impl IntegerType {
    /// Compact tag for concrete fixed-width integers: `bits` for signed,
    /// `0x1_0000 | bits` for unsigned, and `0` for symbolic widths, addresses,
    /// or unbounded integers. Enables branch-light cross-crate type checks.
    #[inline(always)]
    pub const fn fast_fixed_tag(self) -> u32 {
        match self.kind {
            IntegerKind::Fixed(IntegerSign::Signed, IntegerWidth::Bits(bits)) => bits as u32,
            IntegerKind::Fixed(IntegerSign::Unsigned, IntegerWidth::Bits(bits)) => {
                0x1_0000 | (bits as u32)
            }
            IntegerKind::Fixed(_, IntegerWidth::Parameter(_))
            | IntegerKind::Address(_)
            | IntegerKind::Unbounded(_) => 0,
        }
    }

    pub fn admits_exact_add_operands(self, left: Self, right: Self) -> bool {
        let count = Self {
            kind: IntegerKind::Fixed(IntegerSign::Unsigned, IntegerWidth::Bits(64)),
        };
        if self.is_address() {
            (left == self && right == count) || (left == count && right == self)
        } else {
            left == self && right == self
        }
    }

    pub fn exact_add_values(
        self,
        left_type: Self,
        left: IntegerValue,
        right_type: Self,
        right: IntegerValue,
    ) -> Option<IntegerValue> {
        if !self.admits_exact_add_operands(left_type, right_type)
            || !left_type.admits(left)
            || !right_type.admits(right)
        {
            return None;
        }
        let result = match (left, right) {
            (IntegerValue::Unsigned(left), IntegerValue::Unsigned(right)) => {
                IntegerValue::Unsigned(left.checked_add(right)?)
            }
            (IntegerValue::Signed(left), IntegerValue::Signed(right)) => {
                IntegerValue::Signed(left.checked_add(right)?)
            }
            _ => return None,
        };
        self.admits(result).then_some(result)
    }

    pub fn admits_exact_subtract_operands(self, left: Self, right: Self) -> bool {
        let count = Self::new(IntegerSign::Unsigned, 64).expect("u64 count");
        if left.is_address() {
            (self == left && right == count) || (self == count && right == left)
        } else {
            !self.is_address() && left == self && right == self
        }
    }

    pub fn exact_subtract_values(
        self,
        left_type: Self,
        left: IntegerValue,
        right_type: Self,
        right: IntegerValue,
    ) -> Option<IntegerValue> {
        if !self.admits_exact_subtract_operands(left_type, right_type)
            || !left_type.admits(left)
            || !right_type.admits(right)
        {
            return None;
        }
        let result = match (left, right) {
            (IntegerValue::Unsigned(left), IntegerValue::Unsigned(right)) => {
                IntegerValue::Unsigned(left.checked_sub(right)?)
            }
            (IntegerValue::Signed(left), IntegerValue::Signed(right)) => {
                IntegerValue::Signed(left.checked_sub(right)?)
            }
            _ => return None,
        };
        self.admits(result).then_some(result)
    }

    pub fn can_exact_cast_to(self, target: Self) -> bool {
        matches!(
            (self.carrier(), target.carrier()),
            (
                IntegerCarrier::Fixed | IntegerCarrier::Unbounded,
                IntegerCarrier::Fixed | IntegerCarrier::Unbounded
            ) | (IntegerCarrier::Fixed, IntegerCarrier::Address)
                | (IntegerCarrier::Address, IntegerCarrier::Fixed)
        )
    }

    pub fn exact_cast_value_to(self, target: Self, value: IntegerValue) -> Option<IntegerValue> {
        if !self.can_exact_cast_to(target) || !self.admits(value) {
            return None;
        }
        let converted = match (target.sign(), value) {
            (IntegerSign::Signed, IntegerValue::Signed(value)) => IntegerValue::Signed(value),
            (IntegerSign::Signed, IntegerValue::Unsigned(value)) => {
                IntegerValue::Signed(i128::try_from(value).ok()?)
            }
            (IntegerSign::Unsigned, IntegerValue::Signed(value)) => {
                IntegerValue::Unsigned(u128::try_from(value).ok()?)
            }
            (IntegerSign::Unsigned, IntegerValue::Unsigned(value)) => IntegerValue::Unsigned(value),
        };
        target.admits(converted).then_some(converted)
    }

    pub const fn zero(self) -> IntegerValue {
        match self.sign() {
            IntegerSign::Signed => IntegerValue::Signed(0),
            IntegerSign::Unsigned => IntegerValue::Unsigned(0),
        }
    }

    pub const fn one(self) -> IntegerValue {
        match self.sign() {
            IntegerSign::Signed => IntegerValue::Signed(1),
            IntegerSign::Unsigned => IntegerValue::Unsigned(1),
        }
    }

    /// The least value of a closed width that fits a compact `IntegerValue`;
    /// `None` at a parameter width or when the signed minimum exceeds `i128`.
    pub fn minimum_value(self) -> Option<IntegerValue> {
        if self.is_unbounded() && self.sign() == IntegerSign::Unsigned {
            return Some(self.zero());
        }
        let bits = self.bits()?;
        match self.sign() {
            IntegerSign::Unsigned => Some(IntegerValue::Unsigned(0)),
            IntegerSign::Signed if bits == 128 => Some(IntegerValue::Signed(i128::MIN)),
            IntegerSign::Signed if bits < 128 => {
                Some(IntegerValue::Signed(-(1_i128 << (bits - 1))))
            }
            IntegerSign::Signed => None,
        }
    }

    /// The greatest value of a closed width that fits a compact `IntegerValue`;
    /// `None` at a parameter width or when the maximum exceeds 128 bits.
    pub fn maximum_value(self) -> Option<IntegerValue> {
        let bits = self.bits()?;
        if bits > 128 {
            return None;
        }
        Some(match self.sign() {
            IntegerSign::Signed if bits == 128 => IntegerValue::Signed(i128::MAX),
            IntegerSign::Signed => IntegerValue::Signed((1_i128 << (bits - 1)) - 1),
            IntegerSign::Unsigned if bits == 128 => IntegerValue::Unsigned(u128::MAX),
            IntegerSign::Unsigned => IntegerValue::Unsigned((1_u128 << bits) - 1),
        })
    }

    /// The least value of any concrete integer type as an exact `BigInt`.
    pub fn minimum_big(self) -> Option<bignum::BigInt> {
        if self.is_unbounded() {
            return (self.sign() == IntegerSign::Unsigned).then(bignum::BigInt::zero);
        }
        let bits = usize::from(self.bits()?);
        Some(match self.sign() {
            IntegerSign::Unsigned => bignum::BigInt::zero(),
            IntegerSign::Signed => bignum::BigInt::from_u64(1).shl_bits(bits - 1).negate(),
        })
    }

    /// The greatest value of any concrete integer type as an exact `BigInt`.
    pub fn maximum_big(self) -> Option<bignum::BigInt> {
        let bits = usize::from(self.bits()?);
        let exponent = match self.sign() {
            IntegerSign::Unsigned => bits,
            IntegerSign::Signed => bits - 1,
        };
        Some(
            bignum::BigInt::from_u64(1)
                .shl_bits(exponent)
                .sub(&bignum::BigInt::from_u64(1)),
        )
    }

    /// Returns true if every value of `self` fits in `target`: strictly wider
    /// fixed types, fixed types into sign-compatible unbounded types, or
    /// unbounded `u` into unbounded `i`.
    pub fn can_widen_to(self, target: Self) -> bool {
        if self == target || self.is_address() || target.is_address() {
            return false;
        }
        match (self.carrier(), target.carrier()) {
            (IntegerCarrier::Fixed, IntegerCarrier::Fixed) => {
                let (Some(bits), Some(target_bits)) = (self.bits(), target.bits()) else {
                    return false;
                };
                bits < target_bits
                    && (self.sign() == target.sign()
                        || matches!(
                            (self.sign(), target.sign()),
                            (IntegerSign::Unsigned, IntegerSign::Signed)
                        ))
            }
            (IntegerCarrier::Fixed, IntegerCarrier::Unbounded) => {
                target.sign() == IntegerSign::Signed || self.sign() == IntegerSign::Unsigned
            }
            (IntegerCarrier::Unbounded, IntegerCarrier::Unbounded) => {
                self.sign() == IntegerSign::Unsigned && target.sign() == IntegerSign::Signed
            }
            _ => false,
        }
    }

    pub fn widen_value_to(self, target: Self, value: IntegerValue) -> Option<IntegerValue> {
        if !self.can_widen_to(target) || !self.admits(value) {
            return None;
        }
        match (target.sign(), value) {
            (IntegerSign::Signed, IntegerValue::Unsigned(value)) => {
                Some(IntegerValue::Signed(i128::try_from(value).ok()?))
            }
            (IntegerSign::Signed, IntegerValue::Signed(value)) => Some(IntegerValue::Signed(value)),
            (IntegerSign::Unsigned, IntegerValue::Unsigned(value)) => {
                Some(IntegerValue::Unsigned(value))
            }
            (IntegerSign::Unsigned, IntegerValue::Signed(_)) => None,
        }
    }

    pub fn new(sign: IntegerSign, bits: u16) -> Result<Self, PropositionError> {
        if !(1..=MAXIMUM_FIXED_INTEGER_WIDTH).contains(&bits) {
            return Err(PropositionError::InvalidIntegerWidth(bits));
        }
        Ok(Self {
            kind: IntegerKind::Fixed(sign, IntegerWidth::Bits(bits)),
        })
    }

    /// Creates a rigid symbolic width without knowing its value or proving it
    /// positive; formation remains an ordinary proof check with no host bounds.
    pub const fn parameterized(sign: IntegerSign, parameter: WidthParameter) -> Self {
        Self {
            kind: IntegerKind::Fixed(sign, IntegerWidth::Parameter(parameter)),
        }
    }

    /// Type of a width binder: `u64` (`wiki/spec/language/generics.md`,
    /// "Integer carrier constraints").
    pub const fn width_binder() -> Self {
        Self {
            kind: IntegerKind::Fixed(IntegerSign::Unsigned, IntegerWidth::Bits(64)),
        }
    }

    // The checker's statement of a source carrier. Widths above
    // `MAXIMUM_FIXED_INTEGER_WIDTH` are refused rather than narrowed.
    pub fn from_fixed(carrier: FixedInteger) -> Option<Self> {
        Self::new(carrier.sign(), u16::try_from(carrier.width()).ok()?).ok()
    }

    pub fn address(bits: u16) -> Result<Self, PropositionError> {
        if !(1..=128).contains(&bits) {
            return Err(PropositionError::InvalidIntegerWidth(bits));
        }
        Ok(Self {
            kind: IntegerKind::Address(bits),
        })
    }

    pub const fn supported_address_representation() -> Self {
        Self {
            kind: IntegerKind::Address(64),
        }
    }

    /// The computational integer named by a bare `i` or `u`.
    pub const fn unbounded(sign: IntegerSign) -> Self {
        Self {
            kind: IntegerKind::Unbounded(sign),
        }
    }

    #[inline]
    pub const fn carrier(self) -> IntegerCarrier {
        match self.kind {
            IntegerKind::Fixed(_, _) => IntegerCarrier::Fixed,
            IntegerKind::Address(_) => IntegerCarrier::Address,
            IntegerKind::Unbounded(_) => IntegerCarrier::Unbounded,
        }
    }

    #[inline]
    pub const fn is_address(self) -> bool {
        matches!(self.kind, IntegerKind::Address(_))
    }

    #[inline]
    pub const fn is_unbounded(self) -> bool {
        matches!(self.kind, IntegerKind::Unbounded(_))
    }

    /// Fixed-width or unbounded computational integer (excludes address).
    #[inline]
    pub const fn is_computational(self) -> bool {
        matches!(
            self.kind,
            IntegerKind::Fixed(_, _) | IntegerKind::Unbounded(_)
        )
    }

    #[inline]
    pub const fn sign(self) -> IntegerSign {
        match self.kind {
            IntegerKind::Fixed(sign, _) | IntegerKind::Unbounded(sign) => sign,
            IntegerKind::Address(_) => IntegerSign::Unsigned,
        }
    }

    /// An unbounded integer has no width, including before specialization.
    #[inline]
    pub const fn width(self) -> Option<IntegerWidth> {
        match self.kind {
            IntegerKind::Fixed(_, width) => Some(width),
            IntegerKind::Address(bits) => Some(IntegerWidth::Bits(bits)),
            IntegerKind::Unbounded(_) => None,
        }
    }

    pub fn write_width_identity(self, write: impl FnMut(&[u8])) {
        if let Some(width) = self.width() {
            width.write_identity(write);
        }
    }

    /// The number of bits of a closed width; `None` at a parameter width.
    #[inline]
    pub const fn bits(self) -> Option<u16> {
        match self.width() {
            Some(IntegerWidth::Bits(bits)) => Some(bits),
            Some(IntegerWidth::Parameter(_)) | None => None,
        }
    }

    /// Converts `value` to a compact `IntegerValue` if both the host 128-bit
    /// word and this integer type can represent it. Returns `None` for
    /// parameterized widths, which are checked as proof requirements instead.
    pub fn compact_literal(self, value: &bignum::BigInt) -> Option<IntegerValue> {
        let compact = match self.sign() {
            IntegerSign::Signed => IntegerValue::Signed(i128::try_from(value).ok()?),
            IntegerSign::Unsigned => IntegerValue::Unsigned(u128::try_from(value).ok()?),
        };
        self.admits(compact).then_some(compact)
    }

    #[inline]
    pub fn admits(self, value: IntegerValue) -> bool {
        if self.is_unbounded() {
            return matches!(
                (self.sign(), value),
                (IntegerSign::Signed, IntegerValue::Signed(_))
                    | (IntegerSign::Unsigned, IntegerValue::Unsigned(_))
            );
        }
        let Some(bits) = self.bits() else {
            return false;
        };
        match (self.sign(), value) {
            (IntegerSign::Signed, IntegerValue::Signed(value)) => {
                bits >= 128 || {
                    let limit = 1_i128 << (bits - 1);
                    (-limit..limit).contains(&value)
                }
            }
            (IntegerSign::Unsigned, IntegerValue::Unsigned(value)) => {
                bits >= 128 || value < (1_u128 << bits)
            }
            _ => false,
        }
    }

    /// Returns true if `value` fits in this concrete or unbounded integer type.
    pub fn admits_big(self, value: &bignum::BigInt) -> bool {
        match self.kind {
            IntegerKind::Unbounded(sign) => sign == IntegerSign::Signed || !value.is_negative(),
            IntegerKind::Fixed(_, IntegerWidth::Parameter(_)) => false,
            IntegerKind::Fixed(sign, IntegerWidth::Bits(bits)) => {
                FixedInteger::new(sign, u64::from(bits))
                    .is_some_and(|carrier| carrier.admits(value))
            }
            IntegerKind::Address(bits) => FixedInteger::new(IntegerSign::Unsigned, u64::from(bits))
                .is_some_and(|carrier| carrier.admits(value)),
        }
    }
    fn admits_both(self, left: IntegerValue, right: IntegerValue) -> Option<()> {
        (self.admits(left) && self.admits(right)).then_some(())
    }

    pub fn compare(self, left: IntegerValue, right: IntegerValue) -> Option<Ordering> {
        self.compare_with(left, self, right)
    }

    pub fn compare_with(
        self,
        left: IntegerValue,
        right_type: Self,
        right: IntegerValue,
    ) -> Option<Ordering> {
        if !self.admits(left)
            || !right_type.admits(right)
            || (self != right_type && (self.is_address() || right_type.is_address()))
        {
            return None;
        }
        Some(match (left, right) {
            (IntegerValue::Unsigned(left), IntegerValue::Unsigned(right)) => left.cmp(&right),
            (IntegerValue::Signed(left), IntegerValue::Signed(right)) => left.cmp(&right),
            (IntegerValue::Signed(left), IntegerValue::Unsigned(right)) => {
                if left < 0 {
                    Ordering::Less
                } else {
                    (left as u128).cmp(&right)
                }
            }
            (IntegerValue::Unsigned(left), IntegerValue::Signed(right)) => {
                if right < 0 {
                    Ordering::Greater
                } else {
                    left.cmp(&(right as u128))
                }
            }
        })
    }

    pub fn bitwise_and(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.bitwise(
            left,
            right,
            |left, right| left & right,
            |left, right| left & right,
        )
    }

    pub fn bitwise_or(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.bitwise(
            left,
            right,
            |left, right| left | right,
            |left, right| left | right,
        )
    }

    pub fn bitwise_xor(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.bitwise(
            left,
            right,
            |left, right| left ^ right,
            |left, right| left ^ right,
        )
    }

    pub fn bitwise_not(self, operand: IntegerValue) -> Option<IntegerValue> {
        if !self.admits(operand) {
            return None;
        }
        match (self.sign(), operand) {
            (IntegerSign::Signed, IntegerValue::Signed(operand)) => {
                Some(IntegerValue::Signed(!operand))
            }
            (IntegerSign::Unsigned, IntegerValue::Unsigned(operand)) => {
                let mask = bit_width_mask(self.bits()?)?;
                Some(IntegerValue::Unsigned(!operand & mask))
            }
            _ => None,
        }
    }

    fn bitwise(
        self,
        left: IntegerValue,
        right: IntegerValue,
        signed: impl FnOnce(i128, i128) -> i128,
        unsigned: impl FnOnce(u128, u128) -> u128,
    ) -> Option<IntegerValue> {
        self.admits_both(left, right)?;
        self.dispatch_sign(
            left,
            right,
            |left, right| Some(IntegerValue::Unsigned(unsigned(left, right))),
            |left, right| Some(IntegerValue::Signed(signed(left, right))),
        )
    }

    fn dispatch_sign(
        self,
        left: IntegerValue,
        right: IntegerValue,
        unsigned: impl FnOnce(u128, u128) -> Option<IntegerValue>,
        signed: impl FnOnce(i128, i128) -> Option<IntegerValue>,
    ) -> Option<IntegerValue> {
        self.admits_both(left, right)?;
        match (self.sign(), left, right) {
            (
                IntegerSign::Unsigned,
                IntegerValue::Unsigned(left),
                IntegerValue::Unsigned(right),
            ) => unsigned(left, right),
            (IntegerSign::Signed, IntegerValue::Signed(left), IntegerValue::Signed(right)) => {
                signed(left, right)
            }
            _ => None,
        }
    }

    fn signed_minimum(self) -> Option<i128> {
        match self.minimum_value()? {
            IntegerValue::Signed(minimum) => Some(minimum),
            IntegerValue::Unsigned(_) => None,
        }
    }

    fn signed_truncating_or(
        self,
        left: i128,
        right: i128,

        operation: impl Fn(i128, i128) -> Option<i128>,
        on_overflow: Option<IntegerValue>,
    ) -> Option<IntegerValue> {
        if self.bits()? > 128 {
            let result = IntegerValue::Signed(operation(left, right)?);
            return self.admits(result).then_some(result);
        }
        let minimum = self.signed_minimum()?;
        if left == minimum && right == -1 {
            on_overflow
        } else {
            let result = IntegerValue::Signed(operation(left, right)?);
            self.admits(result).then_some(result)
        }
    }

    wrapping_arith! {
        wrapping_add : wrapping_add ;
    }

    exact_arith! {
        exact_add : checked_add ;
        exact_sub : checked_sub ;
        exact_mul : checked_mul ;
        exact_div : checked_div ;
    }

    pub fn exact_rem(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.admits_both(left, right)?;
        let result = self.dispatch_sign(
            left,
            right,
            |left, right| Some(IntegerValue::Unsigned(left.checked_rem(right)?)),
            |left, right| {
                Some({
                    if self.signed_minimum().is_some_and(|minimum| left == minimum) && right == -1 {
                        return None;
                    }
                    IntegerValue::Signed(left.checked_rem(right)?)
                })
            },
        )?;
        self.admits(result).then_some(result)
    }

    pub fn wrapping_div(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.admits_both(left, right)?;
        self.dispatch_sign(
            left,
            right,
            |left, right| Some(IntegerValue::Unsigned(left.checked_div(right)?)),
            |left, right| {
                self.signed_truncating_or(
                    left,
                    right,
                    |left, right| left.checked_div(right),
                    self.signed_minimum().map(IntegerValue::Signed),
                )
            },
        )
    }

    pub fn wrapping_rem(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.admits_both(left, right)?;
        self.dispatch_sign(
            left,
            right,
            |left, right| Some(IntegerValue::Unsigned(left.checked_rem(right)?)),
            |left, right| {
                self.signed_truncating_or(
                    left,
                    right,
                    |left, right| left.checked_rem(right),
                    Some(IntegerValue::Signed(0)),
                )
            },
        )
    }

    pub fn saturating_div(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.admits_both(left, right)?;
        self.dispatch_sign(
            left,
            right,
            |left, right| Some(IntegerValue::Unsigned(left.checked_div(right)?)),
            |left, right| {
                self.signed_truncating_or(
                    left,
                    right,
                    |left, right| left.checked_div(right),
                    self.maximum_value(),
                )
            },
        )
    }

    pub fn saturating_rem(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.wrapping_rem(left, right)
    }

    wrapping_arith! {
        wrapping_sub : wrapping_sub ;
    }

    wrapping_arith! {
        wrapping_mul : wrapping_mul ;
    }

    pub fn wrapping_shift_left(
        self,
        value: IntegerValue,
        count_type: IntegerType,
        count: IntegerValue,
    ) -> Option<IntegerValue> {
        if !self.admits(value) || !count_type.admits(count) {
            return None;
        }
        let count = wrapping_shift_count(self.bits()?, count)?;
        let mask = self.bit_mask()?;
        match (self.sign(), value) {
            (IntegerSign::Unsigned, IntegerValue::Unsigned(value)) => {
                Some(IntegerValue::Unsigned(value.wrapping_shl(count) & mask))
            }
            (IntegerSign::Signed, IntegerValue::Signed(value)) => Some(IntegerValue::Signed(
                self.signed_from_bits((value as u128).wrapping_shl(count) & mask)?,
            )),
            _ => None,
        }
    }

    pub fn wrapping_shift_right(
        self,
        value: IntegerValue,
        count_type: IntegerType,
        count: IntegerValue,
    ) -> Option<IntegerValue> {
        if !self.admits(value) || !count_type.admits(count) {
            return None;
        }
        let count = wrapping_shift_count(self.bits()?, count)?;
        match (self.sign(), value) {
            (IntegerSign::Unsigned, IntegerValue::Unsigned(value)) => {
                Some(IntegerValue::Unsigned(value >> count))
            }
            (IntegerSign::Signed, IntegerValue::Signed(value)) => {
                Some(IntegerValue::Signed(value >> count))
            }
            _ => None,
        }
    }

    fn exact_shift_count(self, count: IntegerValue) -> Option<u32> {
        let bits = u128::from(self.bits()?);
        match count {
            IntegerValue::Unsigned(count) => {
                (count < bits).then(|| u32::try_from(count).ok()).flatten()
            }
            IntegerValue::Signed(count) => (count >= 0 && (count as u128) < bits)
                .then(|| u32::try_from(count).ok())
                .flatten(),
        }
    }

    pub fn exact_shift_right(
        self,
        value: IntegerValue,
        count_type: IntegerType,
        count: IntegerValue,
    ) -> Option<IntegerValue> {
        if !self.admits(value) || !count_type.admits(count) {
            return None;
        }
        let count = self.exact_shift_count(count)?;
        match (self.sign(), value) {
            (IntegerSign::Unsigned, IntegerValue::Unsigned(value)) => {
                Some(IntegerValue::Unsigned(value >> count))
            }
            (IntegerSign::Signed, IntegerValue::Signed(value)) => {
                Some(IntegerValue::Signed(value >> count))
            }
            _ => None,
        }
    }

    pub fn exact_shift_left(
        self,
        value: IntegerValue,
        count_type: IntegerType,
        count: IntegerValue,
    ) -> Option<IntegerValue> {
        if !self.admits(value) || !count_type.admits(count) {
            return None;
        }
        let count = self.exact_shift_count(count)?;
        match (self.sign(), value) {
            (IntegerSign::Unsigned, IntegerValue::Unsigned(value)) => {
                let IntegerValue::Unsigned(maximum) = self.maximum_value()? else {
                    return None;
                };
                (value <= (maximum >> count))
                    .then_some(IntegerValue::Unsigned(value.wrapping_shl(count)))
            }
            (IntegerSign::Signed, IntegerValue::Signed(value)) => {
                let (IntegerValue::Signed(minimum), IntegerValue::Signed(maximum)) =
                    (self.minimum_value()?, self.maximum_value()?)
                else {
                    return None;
                };
                if value < (minimum >> count) || value > (maximum >> count) {
                    return None;
                }
                Some(IntegerValue::Signed(self.signed_from_bits(
                    (value as u128).wrapping_shl(count) & self.bit_mask()?,
                )?))
            }
            _ => None,
        }
    }

    fn bit_mask(self) -> Option<u128> {
        bit_width_mask(self.bits()?)
    }

    fn signed_from_bits(self, bits: u128) -> Option<i128> {
        let width = self.bits()?;
        let mask = bit_width_mask(width)?;
        Some(if width == 128 || bits & (1_u128 << (width - 1)) == 0 {
            bits as i128
        } else {
            (bits | !mask) as i128
        })
    }

    pub fn saturating_add(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.admits_both(left, right)?;
        let bits = self.bits()?;
        if bits > 128 {
            return None;
        }
        self.dispatch_sign(
            left,
            right,
            |left, right| {
                let maximum = if bits == 128 {
                    u128::MAX
                } else {
                    (1_u128 << bits) - 1
                };
                Some(IntegerValue::Unsigned(
                    left.saturating_add(right).min(maximum),
                ))
            },
            |left, right| {
                let value = if bits == 128 {
                    left.saturating_add(right)
                } else {
                    let limit = 1_i128 << (bits - 1);
                    (left + right).clamp(-limit, limit - 1)
                };
                Some(IntegerValue::Signed(value))
            },
        )
    }

    pub fn saturating_sub(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.admits_both(left, right)?;
        let bits = self.bits()?;
        if bits > 128 {
            return None;
        }
        self.dispatch_sign(
            left,
            right,
            |left, right| Some(IntegerValue::Unsigned(left.saturating_sub(right))),
            |left, right| {
                let value = if bits == 128 {
                    left.saturating_sub(right)
                } else {
                    let limit = 1_i128 << (bits - 1);
                    (left - right).clamp(-limit, limit - 1)
                };
                Some(IntegerValue::Signed(value))
            },
        )
    }

    pub fn saturating_mul(self, left: IntegerValue, right: IntegerValue) -> Option<IntegerValue> {
        self.admits_both(left, right)?;
        let bits = self.bits()?;
        if bits > 128 {
            return None;
        }
        self.dispatch_sign(
            left,
            right,
            |left, right| {
                let maximum = if bits == 128 {
                    u128::MAX
                } else {
                    (1_u128 << bits) - 1
                };
                Some(IntegerValue::Unsigned(
                    left.saturating_mul(right).min(maximum),
                ))
            },
            |left, right| {
                let value = if bits == 128 {
                    left.saturating_mul(right)
                } else {
                    let limit = 1_i128 << (bits - 1);
                    left.saturating_mul(right).clamp(-limit, limit - 1)
                };
                Some(IntegerValue::Signed(value))
            },
        )
    }

    /// Exact mathematical `BigInt` value of a compact `IntegerValue`.
    pub fn big_from_compact(value: IntegerValue) -> bignum::BigInt {
        match value {
            IntegerValue::Signed(value) => bignum::BigInt::from_i128(value),
            IntegerValue::Unsigned(value) => bignum::BigInt::from_u128(value),
        }
    }

    pub fn compare_big_with(
        self,
        left: &bignum::BigInt,
        right_type: Self,
        right: &bignum::BigInt,
    ) -> Option<Ordering> {
        if !self.admits_big(left)
            || !right_type.admits_big(right)
            || (self != right_type && (self.is_address() || right_type.is_address()))
        {
            return None;
        }
        Some(left.cmp(right))
    }

    pub fn exact_add_big(
        self,
        left_type: Self,
        left: &bignum::BigInt,
        right_type: Self,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_exact_add_operands(left_type, right_type)
            || !left_type.admits_big(left)
            || !right_type.admits_big(right)
        {
            return None;
        }
        let result = left.add(right);
        self.admits_big(&result).then_some(result)
    }

    pub fn exact_sub_big(
        self,
        left_type: Self,
        left: &bignum::BigInt,
        right_type: Self,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_exact_subtract_operands(left_type, right_type)
            || !left_type.admits_big(left)
            || !right_type.admits_big(right)
        {
            return None;
        }
        let result = left.sub(right);
        self.admits_big(&result).then_some(result)
    }

    pub fn exact_mul_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        let result = left.mul(right);
        self.admits_big(&result).then_some(result)
    }

    pub fn exact_div_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) || right.is_zero() {
            return None;
        }
        let (quotient, _) = left.div_rem(right)?;
        self.admits_big(&quotient).then_some(quotient)
    }

    pub fn exact_rem_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) || right.is_zero() {
            return None;
        }
        if self.sign() == IntegerSign::Signed
            && i128::try_from(right).ok() == Some(-1)
            && left.is_negative()
            && self.minimum_big().as_ref() == Some(left)
        {
            return None;
        }
        let (_, remainder) = left.div_rem(right)?;
        self.admits_big(&remainder).then_some(remainder)
    }

    pub fn wrap_big(self, value: &bignum::BigInt) -> Option<bignum::BigInt> {
        let bits = usize::from(self.bits()?);
        if self.admits_big(value) {
            return Some(value.clone());
        }
        let modulus = bignum::BigInt::from_u64(1).shl_bits(bits);
        let (_, mut remainder) = value.div_rem(&modulus)?;
        if remainder.is_negative() {
            remainder = remainder.add(&modulus);
        }
        if self.sign() == IntegerSign::Signed {
            let half = bignum::BigInt::from_u64(1).shl_bits(bits - 1);
            if remainder >= half {
                remainder = remainder.sub(&modulus);
            }
        }
        Some(remainder)
    }

    pub fn saturate_big(self, value: &bignum::BigInt) -> Option<bignum::BigInt> {
        if self.bits().is_some() && self.admits_big(value) {
            return Some(value.clone());
        }
        let min = self.minimum_big()?;
        let max = self.maximum_big()?;
        Some(if value < &min {
            min
        } else if value > &max {
            max
        } else {
            value.clone()
        })
    }

    pub fn wrapping_add_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        self.wrap_big(&left.add(right))
    }

    pub fn wrapping_sub_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        self.wrap_big(&left.sub(right))
    }

    pub fn wrapping_mul_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        self.wrap_big(&left.mul(right))
    }

    pub fn wrapping_div_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) || right.is_zero() {
            return None;
        }
        let (quotient, _) = left.div_rem(right)?;
        if self.admits_big(&quotient) {
            Some(quotient)
        } else if self.sign() == IntegerSign::Signed
            && i128::try_from(right).ok() == Some(-1)
            && left.is_negative()
        {
            let minimum = self.minimum_big()?;
            (&minimum == left).then_some(minimum)
        } else {
            None
        }
    }

    pub fn wrapping_rem_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) || right.is_zero() {
            return None;
        }
        if self.sign() == IntegerSign::Signed
            && i128::try_from(right).ok() == Some(-1)
            && left.is_negative()
            && self.minimum_big().as_ref() == Some(left)
        {
            return Some(bignum::BigInt::zero());
        }
        let (_, remainder) = left.div_rem(right)?;
        self.admits_big(&remainder).then_some(remainder)
    }

    pub fn saturating_add_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        self.saturate_big(&left.add(right))
    }

    pub fn saturating_sub_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        self.saturate_big(&left.sub(right))
    }

    pub fn saturating_mul_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        self.saturate_big(&left.mul(right))
    }

    pub fn saturating_div_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) || right.is_zero() {
            return None;
        }
        let (quotient, _) = left.div_rem(right)?;
        if self.admits_big(&quotient) {
            Some(quotient)
        } else if self.sign() == IntegerSign::Signed
            && i128::try_from(right).ok() == Some(-1)
            && left.is_negative()
            && self.minimum_big().as_ref() == Some(left)
        {
            self.maximum_big()
        } else {
            None
        }
    }

    pub fn saturating_rem_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        self.wrapping_rem_big(left, right)
    }

    pub fn bitwise_and_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        let result = left.bitwise(right, bignum::IntegerBitwiseOperation::And);
        self.admits_big(&result).then_some(result)
    }

    pub fn bitwise_or_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        let result = left.bitwise(right, bignum::IntegerBitwiseOperation::Or);
        self.admits_big(&result).then_some(result)
    }

    pub fn bitwise_xor_big(
        self,
        left: &bignum::BigInt,
        right: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(left) || !self.admits_big(right) {
            return None;
        }
        let result = left.bitwise(right, bignum::IntegerBitwiseOperation::Xor);
        self.admits_big(&result).then_some(result)
    }

    pub fn bitwise_not_big(self, operand: &bignum::BigInt) -> Option<bignum::BigInt> {
        if !self.admits_big(operand) {
            return None;
        }
        let result = match self.sign() {
            IntegerSign::Signed => operand.add(&bignum::BigInt::from_u64(1)).negate(),
            IntegerSign::Unsigned => self.maximum_big()?.sub(operand),
        };
        self.admits_big(&result).then_some(result)
    }

    fn wrapping_shift_count_big(self, count: &bignum::BigInt) -> Option<usize> {
        let width = bignum::BigInt::from_u64(u64::from(self.bits()?));
        let (_, mut remainder) = count.div_rem(&width)?;
        if remainder.is_negative() {
            remainder = remainder.add(&width);
        }
        usize::try_from(remainder.to_u64()?).ok()
    }

    fn exact_shift_count_big(self, count: &bignum::BigInt) -> Option<usize> {
        if count.is_negative() {
            return None;
        }
        let bits = u64::from(self.bits()?);
        let amount = count.to_u64()?;
        (amount < bits).then_some(amount as usize)
    }

    pub fn wrapping_shift_left_big(
        self,
        value: &bignum::BigInt,
        count_type: Self,
        count: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(value) || !count_type.admits_big(count) {
            return None;
        }
        let count = self.wrapping_shift_count_big(count)?;
        self.wrap_big(&value.shl_bits(count))
    }

    pub fn wrapping_shift_right_big(
        self,
        value: &bignum::BigInt,
        count_type: Self,
        count: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(value) || !count_type.admits_big(count) {
            return None;
        }
        let count = self.wrapping_shift_count_big(count)?;
        let result = value.shr_bits(count);
        self.admits_big(&result).then_some(result)
    }

    pub fn exact_shift_left_big(
        self,
        value: &bignum::BigInt,
        count_type: Self,
        count: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(value) || !count_type.admits_big(count) {
            return None;
        }
        let count = self.exact_shift_count_big(count)?;
        let result = value.shl_bits(count);
        self.admits_big(&result).then_some(result)
    }

    pub fn exact_shift_right_big(
        self,
        value: &bignum::BigInt,
        count_type: Self,
        count: &bignum::BigInt,
    ) -> Option<bignum::BigInt> {
        if !self.admits_big(value) || !count_type.admits_big(count) {
            return None;
        }
        let count = self.exact_shift_count_big(count)?;
        let result = value.shr_bits(count);
        self.admits_big(&result).then_some(result)
    }

    pub fn widen_big_to(self, target: Self, value: &bignum::BigInt) -> Option<bignum::BigInt> {
        if !self.can_widen_to(target) || !self.admits_big(value) {
            return None;
        }
        target.admits_big(value).then(|| value.clone())
    }

    pub fn exact_cast_big_to(self, target: Self, value: &bignum::BigInt) -> Option<bignum::BigInt> {
        if !self.can_exact_cast_to(target) || !self.admits_big(value) {
            return None;
        }
        target.admits_big(value).then(|| value.clone())
    }

    /// Encodes a concrete fixed/address integer value into `ceil(bits / 8)`
    /// little-endian two's-complement bytes (sign-extended in top byte).
    pub fn to_twos_complement_le_bytes(self, value: &bignum::BigInt) -> Option<Vec<u8>> {
        let bits = usize::from(self.bits()?);
        if !self.admits_big(value) {
            return None;
        }
        let byte_len = bits.div_ceil(8);
        let encoded = if value.is_negative() {
            value.add(&bignum::BigInt::from_u64(1).shl_bits(byte_len * 8))
        } else {
            value.clone()
        };
        let mut bytes = vec![0u8; byte_len];
        for (word_index, &word) in encoded.magnitude_words().iter().enumerate() {
            let word_byte_offset = word_index * 8;
            if word_byte_offset >= byte_len {
                break;
            }
            let word_byte_count = (byte_len - word_byte_offset).min(8);
            bytes[word_byte_offset..word_byte_offset + word_byte_count]
                .copy_from_slice(&word.to_le_bytes()[..word_byte_count]);
        }
        Some(bytes)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IntegerValue {
    Signed(i128),
    Unsigned(u128),
}

impl IntegerValue {
    pub fn for_sign(sign: IntegerSign, value: i128) -> Result<Self, std::num::TryFromIntError> {
        match sign {
            IntegerSign::Signed => Ok(Self::Signed(value)),
            IntegerSign::Unsigned => value.try_into().map(Self::Unsigned),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct IntegerMathLiteral {
    negative: bool, // Invariant: never `true` when `magnitude == 0` (no negative zero).
    magnitude: u128,
}

impl IntegerMathLiteral {
    pub fn new(negative: bool, magnitude: u128) -> Result<Self, PropositionError> {
        if negative && magnitude == 0 {
            return Err(PropositionError::NegativeZeroIntegerMathLiteral);
        }
        Ok(Self {
            negative,
            magnitude,
        })
    }

    pub const fn negative(self) -> bool {
        self.negative
    }

    pub const fn magnitude(self) -> u128 {
        self.magnitude
    }

    pub const fn from_integer_value(value: IntegerValue) -> Self {
        match value {
            IntegerValue::Signed(value) => Self {
                negative: value.is_negative(),
                magnitude: value.unsigned_abs(),
            },
            IntegerValue::Unsigned(value) => Self {
                negative: false,
                magnitude: value,
            },
        }
    }

    pub fn as_integer_value(self, integer_type: IntegerType) -> Option<IntegerValue> {
        let value = match integer_type.sign() {
            IntegerSign::Signed if self.negative => {
                if self.magnitude == (i128::MAX as u128) + 1 {
                    IntegerValue::Signed(i128::MIN)
                } else {
                    IntegerValue::Signed(-i128::try_from(self.magnitude).ok()?)
                }
            }
            IntegerSign::Signed => IntegerValue::Signed(i128::try_from(self.magnitude).ok()?),
            IntegerSign::Unsigned if !self.negative => IntegerValue::Unsigned(self.magnitude),
            IntegerSign::Unsigned => return None,
        };
        integer_type.admits(value).then_some(value)
    }
}

#[derive(Debug, record_storage::Record)]
pub enum IntegerMathTerm {
    IntegerLiteral(IntegerMathLiteral),
    MathValue {
        source_type: IntegerType,
        value: ValueId,
    },
    Embed(Box<ScalarTerm>),
    Add(Box<Self>, Box<Self>),
    Subtract(Box<Self>, Box<Self>),
    Multiply(Box<Self>, Box<Self>),
    ShiftLeft {
        value: Box<Self>,
        count: Box<Self>,
    },
    /// Truncating-toward-zero integer quotient (`|integer|::quotient`).
    Quotient(Box<Self>, Box<Self>),
    /// Corresponding integer remainder (`|integer|::remainder` / `%`).
    Remainder(Box<Self>, Box<Self>),
}

impl IntegerMathTerm {
    pub(super) fn append_operands<'a>(&'a self, operands: &mut Vec<&'a Self>) {
        match self {
            Self::MathValue { .. } | Self::IntegerLiteral(_) | Self::Embed(_) => {}
            Self::Add(left, right)
            | Self::Subtract(left, right)
            | Self::Multiply(left, right)
            | Self::Quotient(left, right)
            | Self::Remainder(left, right) => operands.extend([left.as_ref(), right.as_ref()]),
            Self::ShiftLeft { value, count } => operands.extend([value.as_ref(), count.as_ref()]),
        }
    }

    pub fn operands(&self) -> Vec<&IntegerMathTerm> {
        let mut operands = Vec::new();
        self.append_operands(&mut operands);
        operands
    }

    pub fn append_operands_mut<'a>(&'a mut self, operands: &mut Vec<&'a mut Self>) {
        match self {
            Self::MathValue { .. } | Self::IntegerLiteral(_) | Self::Embed(_) => {}
            Self::Add(left, right)
            | Self::Subtract(left, right)
            | Self::Multiply(left, right)
            | Self::Quotient(left, right)
            | Self::Remainder(left, right) => operands.extend([left.as_mut(), right.as_mut()]),
            Self::ShiftLeft { value, count } => operands.extend([value.as_mut(), count.as_mut()]),
        }
    }

    pub fn operands_mut(&mut self) -> Vec<&mut IntegerMathTerm> {
        let mut operands = Vec::new();
        self.append_operands_mut(&mut operands);
        operands
    }

    pub fn try_visit_operands_mut<E>(
        &mut self,
        mut visit: impl FnMut(&mut Self) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::MathValue { .. } | Self::IntegerLiteral(_) | Self::Embed(_) => {}
            Self::Add(left, right)
            | Self::Subtract(left, right)
            | Self::Multiply(left, right)
            | Self::Quotient(left, right)
            | Self::Remainder(left, right) => {
                visit(left)?;
                visit(right)?;
            }
            Self::ShiftLeft { value, count } => {
                visit(value)?;
                visit(count)?;
            }
        }
        Ok(())
    }

    pub fn visit_operands_mut(&mut self, mut visit: impl FnMut(&mut Self)) {
        let _ = self.try_visit_operands_mut::<std::convert::Infallible>(|operand| {
            visit(operand);
            Ok(())
        });
    }

    pub fn literal(value: IntegerValue) -> Self {
        Self::IntegerLiteral(IntegerMathLiteral::from_integer_value(value))
    }

    pub fn big_literal(value: &bignum::BigInt) -> Self {
        if let Some(magnitude) = value.abs().to_u128() {
            return Self::IntegerLiteral(
                IntegerMathLiteral::new(value.is_negative(), magnitude).expect("canonical integer"),
            );
        }
        // Mathematical bounds can exceed every fixed-width integer in the program.
        let literal =
            ScalarTerm::integer_literal(IntegerType::unbounded(IntegerSign::Signed), value.clone())
                .expect("the unbounded signed carrier admits every integer");
        Self::Embed(Box::new(literal))
    }

    /// The least value of `integer`, as a term. A closed width's is its
    /// literal. A parameter width's is `0` unsigned and `-2^(N-1)`
    /// signed, over the width binder's own `u64` value
    /// (`wiki/spec/language/numeric_values.md`, "Width-indexed
    /// integers": "The unsigned range is `0 <= value < 2^N`; the signed
    /// range is `-2^(N-1) <= value < 2^(N-1)`").
    pub fn carrier_minimum(integer: IntegerType) -> Option<Self> {
        if let Some(minimum) = integer.minimum_value() {
            return Some(Self::literal(minimum));
        }
        Some(match integer.sign() {
            IntegerSign::Unsigned => Self::literal(IntegerValue::Unsigned(0)),
            IntegerSign::Signed => Self::Subtract(
                Box::new(Self::literal(IntegerValue::Signed(0))),
                Box::new(Self::width_power(integer, true)?),
            ),
        })
    }

    /// The greatest value of `integer`, as a term: a closed width's
    /// literal, `2^N - 1` unsigned and `2^(N-1) - 1` signed at a
    /// parameter width.
    pub fn carrier_maximum(integer: IntegerType) -> Option<Self> {
        if let Some(maximum) = integer.maximum_value() {
            return Some(Self::literal(maximum));
        }
        Some(Self::Subtract(
            Box::new(Self::width_power(
                integer,
                integer.sign() == IntegerSign::Signed,
            )?),
            Box::new(Self::literal(IntegerValue::Unsigned(1))),
        ))
    }

    /// `2^N`, or `2^(N-1)` when `reduced`, for a parameter width or a
    /// wide concrete width whose endpoint exceeds compact `IntegerValue`.
    fn width_power(integer: IntegerType, reduced: bool) -> Option<Self> {
        let count = match integer.width()? {
            IntegerWidth::Parameter(parameter) => {
                let width = Self::MathValue {
                    source_type: IntegerType::width_binder(),
                    value: parameter.value,
                };
                if reduced {
                    Self::Subtract(
                        Box::new(width),
                        Box::new(Self::literal(IntegerValue::Unsigned(1))),
                    )
                } else {
                    width
                }
            }
            IntegerWidth::Bits(bits) => {
                let exponent = if reduced { bits.checked_sub(1)? } else { bits };
                Self::literal(IntegerValue::Unsigned(u128::from(exponent)))
            }
        };
        Some(Self::ShiftLeft {
            value: Box::new(Self::literal(IntegerValue::Unsigned(1))),
            count: Box::new(count),
        })
    }

    pub fn embed(term: ScalarTerm) -> Option<Self> {
        term.scalar_type().as_integer()?;
        Some(match term {
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(source_type),
            } => Self::MathValue {
                source_type,
                value: id,
            },
            ScalarTerm::Integer { value, .. } => Self::literal(value),
            term @ (ScalarTerm::Value {
                scalar_type:
                    ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_),
                ..
            }
            | ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | crate::scalar_term_unary_operand!()
            | crate::scalar_term_binary_operands!()) => Self::Embed(Box::new(term)),
        })
    }

    #[inline]
    pub fn validate(&self) -> Result<(), PropositionError> {
        self.validate_bounded(32)
    }

    fn validate_bounded(&self, depth: u8) -> Result<(), PropositionError> {
        if depth == 0 {
            return self.validate_iterative();
        }
        match self {
            Self::MathValue { .. } => Ok(()),
            Self::Embed(term) => Self::validate_embed(term),
            Self::IntegerLiteral(literal) => {
                if literal.negative && literal.magnitude == 0 {
                    return Err(PropositionError::NegativeZeroIntegerMathLiteral);
                }
                Ok(())
            }
            Self::Add(left, right)
            | Self::Subtract(left, right)
            | Self::Multiply(left, right)
            | Self::Quotient(left, right)
            | Self::Remainder(left, right) => {
                left.validate_bounded(depth - 1)?;
                right.validate_bounded(depth - 1)
            }
            Self::ShiftLeft { value, count } => {
                value.validate_bounded(depth - 1)?;
                count.validate_bounded(depth - 1)
            }
        }
    }

    fn validate_embed(term: &ScalarTerm) -> Result<(), PropositionError> {
        term.validate()?;
        if term.scalar_type().as_integer().is_none() {
            return Err(PropositionError::IntegerMathEmbeddingNotInteger);
        }
        if matches!(term, ScalarTerm::Value { .. } | ScalarTerm::Integer { .. }) {
            return Err(PropositionError::NonCanonicalIntegerMathEmbedding);
        }
        Ok(())
    }

    #[cold]
    fn validate_iterative(&self) -> Result<(), PropositionError> {
        let mut pending = Vec::new();
        let mut next = Some(self);
        while let Some(term) = next.take().or_else(|| pending.pop()) {
            match term {
                Self::MathValue { .. } => {}
                Self::Embed(term) => Self::validate_embed(term)?,
                Self::IntegerLiteral(literal) => {
                    if literal.negative && literal.magnitude == 0 {
                        return Err(PropositionError::NegativeZeroIntegerMathLiteral);
                    }
                }
                Self::Add(left, right)
                | Self::Subtract(left, right)
                | Self::Multiply(left, right)
                | Self::Quotient(left, right)
                | Self::Remainder(left, right) => {
                    pending.push(right);
                    next = Some(left);
                }
                Self::ShiftLeft { value, count } => {
                    pending.push(count);
                    next = Some(value);
                }
            }
        }
        Ok(())
    }
}

fn wrapping_shift_count(width: u16, count: IntegerValue) -> Option<u32> {
    let width = u128::from(width);
    match count {
        IntegerValue::Unsigned(count) => u32::try_from(count % width).ok(),
        IntegerValue::Signed(count) => {
            let width = i128::try_from(width).ok()?;
            u32::try_from(count.rem_euclid(width)).ok()
        }
    }
}

pub(crate) fn bit_width_mask(bits: u16) -> Option<u128> {
    match bits {
        0 => None,
        1..=127 => Some((1_u128 << bits) - 1),
        128 => Some(u128::MAX),
        _ => None,
    }
}

#[cfg(test)]
mod exact_offsets_tests;
#[cfg(test)]
mod representation_tests;
