// Defines `ScalarAddressModel`, which binds a target's mathematical address
// carrier, semantics version, and cryptographic commitment for proof reasoning.

use crate::ClosedIntegerType;
use std::sync::Arc;

/// The exact target's mathematical interpretation of address inputs. This
/// describes proof values; it supplies no native storage or access authority.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarAddressModel {
    pub target: Arc<str>,
    pub carrier: ClosedIntegerType, // Must have `IntegerCarrier::Address` for `is_mathematical()`.
    pub semantics_version: u32,     // Must be non-zero for `is_mathematical()`.
    pub commitment: [u8; 32],       // Must be non-zero for `is_mathematical()`.
}

impl ScalarAddressModel {
    /// Whether the model fixes an address carrier, a semantics version and a
    /// commitment, so that an address input of the target has a mathematical
    /// meaning a proof can use.
    pub fn is_mathematical(&self) -> bool {
        self.carrier.is_address() && self.semantics_version != 0 && self.commitment != [0; 32]
    }
}
