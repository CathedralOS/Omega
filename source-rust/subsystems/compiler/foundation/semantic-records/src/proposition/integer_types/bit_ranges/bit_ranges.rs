use super::{IntegerSign, IntegerType, IntegerValue, Ordering};

#[derive(Clone, Copy)]
struct KnownBits {
    ones: u128,
    zeros: u128,
}

impl IntegerType {
    pub fn bitwise_and_bounds(
        self,
        left: (IntegerValue, IntegerValue),
        right: (IntegerValue, IntegerValue),
    ) -> Option<(IntegerValue, IntegerValue)> {
        let (low, mut high) = self.bitwise_bounds(left, right, |left, right| KnownBits {
            ones: left.ones & right.ones,
            zeros: left.zeros | right.zeros,
        })?;
        if self.sign == IntegerSign::Unsigned {
            for (_, ceiling) in [left, right] {
                if self.compare(ceiling, high)? == Ordering::Less {
                    high = ceiling;
                }
            }
        }
        Some((low, high))
    }

    pub fn bitwise_or_bounds(
        self,
        left: (IntegerValue, IntegerValue),
        right: (IntegerValue, IntegerValue),
    ) -> Option<(IntegerValue, IntegerValue)> {
        self.bitwise_bounds(left, right, |left, right| KnownBits {
            ones: left.ones | right.ones,
            zeros: left.zeros & right.zeros,
        })
    }

    pub fn bitwise_xor_bounds(
        self,
        left: (IntegerValue, IntegerValue),
        right: (IntegerValue, IntegerValue),
    ) -> Option<(IntegerValue, IntegerValue)> {
        self.bitwise_bounds(left, right, |left, right| KnownBits {
            ones: (left.ones & right.zeros) | (left.zeros & right.ones),
            zeros: (left.ones & right.ones) | (left.zeros & right.zeros),
        })
    }

    fn bitwise_bounds(
        self,
        left: (IntegerValue, IntegerValue),
        right: (IntegerValue, IntegerValue),
        transfer: impl FnOnce(KnownBits, KnownBits) -> KnownBits,
    ) -> Option<(IntegerValue, IntegerValue)> {
        let known_bits = transfer(
            self.interval_known_bits(left)?,
            self.interval_known_bits(right)?,
        );
        let sign_bit = 1_u128 << (self.bits()? - 1);
        let mut lower_bound_bits = known_bits.ones;
        let mut upper_bound_bits = self.bit_range_mask()? & !known_bits.zeros;
        if self.sign == IntegerSign::Signed && (known_bits.ones | known_bits.zeros) & sign_bit == 0
        {
            lower_bound_bits |= sign_bit;
            upper_bound_bits &= !sign_bit;
        }
        Some((
            self.bit_range_value(lower_bound_bits)?,
            self.bit_range_value(upper_bound_bits)?,
        ))
    }

    fn interval_known_bits(self, (low, high): (IntegerValue, IntegerValue)) -> Option<KnownBits> {
        if !self.admits(low) || !self.admits(high) || self.compare(low, high)? == Ordering::Greater
        {
            return None;
        }
        let bits = |value| match value {
            IntegerValue::Signed(value) => value as u128,
            IntegerValue::Unsigned(value) => value,
        };
        if matches!((low, high), (IntegerValue::Signed(low), IntegerValue::Signed(high)) if low < 0 && high >= 0)
        {
            return Some(KnownBits { ones: 0, zeros: 0 });
        }
        let mask = self.bit_range_mask()?;
        let lower_bound_bits = bits(low) & mask;
        let difference = lower_bound_bits ^ (bits(high) & mask);
        let variable_width = u128::BITS - difference.leading_zeros();
        let variable_mask = match variable_width {
            0 => 0,
            128 => u128::MAX,
            width => (1_u128 << width) - 1,
        };
        let fixed_mask = mask & !variable_mask;
        Some(KnownBits {
            ones: lower_bound_bits & fixed_mask,
            zeros: !lower_bound_bits & fixed_mask,
        })
    }

    fn bit_range_mask(self) -> Option<u128> {
        super::bit_width_mask(self.bits()?)
    }

    fn bit_range_value(self, bits: u128) -> Option<IntegerValue> {
        Some(match self.sign {
            IntegerSign::Unsigned => IntegerValue::Unsigned(bits),
            IntegerSign::Signed => {
                let mask = self.bit_range_mask()?;
                let extended = if bits & (1_u128 << (self.bits()? - 1)) != 0 {
                    bits | !mask
                } else {
                    bits
                };
                IntegerValue::Signed(extended as i128)
            }
        })
    }
}

#[cfg(test)]
mod tests;
