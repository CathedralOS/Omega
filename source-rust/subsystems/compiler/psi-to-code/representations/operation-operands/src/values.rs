// Support module defining scalar parameter, result, and edge-binding identities shared across native program forms.

use semantic_vocabulary::{ScalarType, ValueId};
use terminal_psi::StructuralResultDeclaration;

/// Sorted, unique identities. Structural lanes have no scalar ValueId.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SecretValues {
    pub scalars: std::sync::Arc<[ValueId]>,
    pub packed_types: std::sync::Arc<[semantic_vocabulary::StructuralTypeId]>,
    /// Bitset of AArch64 CPU features proved at machine entry via
    /// `requires |arm|::cpu_supports(...)` (`Aarch64FeatureSet::raw_bits`).
    pub entry_aarch64_features_bits: u32,
}

impl SecretValues {
    pub fn is_empty(&self) -> bool {
        self.scalars.is_empty() && self.packed_types.is_empty()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AbstractParameter {
    pub value: ValueId,
    pub scalar_type: ScalarType,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AbstractResult {
    pub value: ValueId,
    pub scalar_type: ScalarType,
}

impl From<terminal_psi::ValueDeclaration> for AbstractResult {
    fn from(declaration: terminal_psi::ValueDeclaration) -> Self {
        Self {
            value: declaration.id,
            scalar_type: declaration.scalar_type,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AbstractFunctionResult {
    Unit,
    Scalar(AbstractResult),
    Structural(StructuralResultDeclaration),
}

impl AbstractFunctionResult {
    pub const fn scalar(&self) -> Option<AbstractResult> {
        match self {
            Self::Unit => None,
            Self::Scalar(result) => Some(*result),
            Self::Structural(_) => None,
        }
    }

    record_storage::enum_variant_accessor!(structural, Structural; StructuralResultDeclaration; Self::Unit | Self::Scalar(_));
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ValueBinding {
    pub parameter: ValueId, // Destination block parameter receiving the value.
    pub argument: ValueId,  // Incoming value supplied by the predecessor edge.
    pub scalar_type: ScalarType,
}

/// The scalar definition which must occupy a physical view on one assembly edge.
/// Adjacent labels retain their individual register versions after native block fusion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssemblyRegisterVersion {
    pub edge: semantic_vocabulary::EdgeId,
    pub view: terminal_psi::AsmRegisterView,
    pub operation: semantic_vocabulary::OperationId,
    pub value: ValueId,
    pub materialization: AssemblyRegisterMaterialization,
}

/// The selected instruction contract whose result establishes the edge value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssemblyRegisterMaterialization {
    IntegerImmediate(semantic_vocabulary::IntegerValue),
}

pub fn binding_arguments(bindings: &[ValueBinding]) -> impl Iterator<Item = ValueId> + '_ {
    bindings.iter().map(|binding| binding.argument)
}

/// One structural argument bound to a destination block's parameter place.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbstractStructuralBinding {
    pub parameter: semantic_vocabulary::PlaceId,
    pub argument: terminal_psi::StructuralArgument,
}
