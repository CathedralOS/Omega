use crate::ClosedIntegerType;

/// The exact target's mathematical interpretation of address inputs. This
/// describes proof values; it supplies no native storage or access authority.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarAddressModel {
    pub target: String,
    pub carrier: ClosedIntegerType,
    pub semantics_version: u32,
    pub commitment: [u8; 32],
}

impl ScalarAddressModel {
    /// Whether the model fixes an address carrier, a semantics version and a
    /// commitment, so that an address input of the target has a mathematical
    /// meaning a proof can use.
    pub fn is_mathematical(&self) -> bool {
        self.carrier.is_address() && self.semantics_version != 0 && self.commitment != [0; 32]
    }
}
