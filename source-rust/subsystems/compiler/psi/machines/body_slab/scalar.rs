use super::{CompactScalarType, MachineBodySlab, offset};
use semantic_vocabulary::{
    CallableContractId, IeeeFloatFormat, IntegerSign, IntegerType, ScalarType,
};

const INDIRECT: u32 = 1 << 31;
impl MachineBodySlab {
    fn intern_type(&mut self, scalar: ScalarType) -> u32 {
        let index = self
            .wide_scalar_types
            .iter()
            .position(|value| *value == scalar)
            .unwrap_or_else(|| {
                self.wide_scalar_types.push(scalar);
                self.wide_scalar_types.len() - 1
            });
        let index = offset(index);
        assert!(index < INDIRECT);
        INDIRECT | index
    }
    pub(super) fn pack_scalar(&mut self, scalar: ScalarType) -> CompactScalarType {
        // Low 16 bits hold the concrete width. Callable identities have 29 payload bits.
        CompactScalarType(match scalar {
            ScalarType::BooleanBits(width) => width.bits().into(),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => 1 << 16,
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => 2 << 16,
            ScalarType::Callable(contract) if contract.get() < 1 << 29 => {
                (1 << 29) | contract.get() as u32
            }
            ScalarType::Callable(_) => self.intern_type(scalar),
            ScalarType::Integer(integer) => {
                let signed = u32::from(integer.sign() == IntegerSign::Signed);
                if integer.is_unbounded() {
                    (3 + signed) << 16
                } else if let Some(bits) = integer.bits() {
                    let tag = if integer.is_address() { 5 } else { 6 + signed };
                    tag << 16 | u32::from(bits)
                } else {
                    self.intern_type(scalar)
                }
            }
        })
    }
}
impl CompactScalarType {
    pub fn decode(self, slab: &MachineBodySlab) -> ScalarType {
        if self.0 & INDIRECT != 0 {
            return slab.wide_scalar_types[(self.0 ^ INDIRECT) as usize];
        }
        if self.0 & (1 << 29) != 0 {
            return ScalarType::Callable(
                CallableContractId::new((self.0 ^ (1 << 29)).into()).expect("callable identity"),
            );
        }
        let bits = self.0 as u16;
        let sign = if matches!(self.0 >> 16, 4 | 7) {
            IntegerSign::Signed
        } else {
            IntegerSign::Unsigned
        };
        match self.0 >> 16 {
            0 => ScalarType::boolean_storage_type(bits.into()).expect("boolean width"),
            1 => ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
            2 => ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            3 | 4 => ScalarType::Integer(IntegerType::unbounded(sign)),
            5 => ScalarType::Integer(IntegerType::address(bits).expect("address width")),
            6 | 7 => ScalarType::Integer(IntegerType::new(sign, bits).expect("fixed width")),
            tag => panic!("invalid scalar tag {tag}"),
        }
    }
}
