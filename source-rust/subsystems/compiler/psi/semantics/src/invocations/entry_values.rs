// Scalar and structural value representations supplied by a receiver at a Psi entry, preserving host-address provenance, wide integers, and path qualifications.

use semantic_vocabulary::{
    IeeeFloatFormat, IeeeFloatValue, IntegerType, IntegerValue, ScalarType, StructuralDomainId,
    StructuralTypeId,
};
use terminal_psi::{StructuralPathSegment, TerminalAccessViewInput};

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum TerminalScalarValue {
    UnsizedBoolean(bool),
    BooleanBits(bool, semantic_vocabulary::BooleanWidth),
    Integer {
        scalar_type: IntegerType,
        value: IntegerValue,
    },
    /// Concrete integer runtime value whose magnitude exceeds compact `i128`/`u128`.
    WideInteger {
        scalar_type: IntegerType,
        value: std::sync::Arc<bignum::BigInt>,
    },
    IeeeFloat(IeeeFloatValue),
    Callable {
        contract: semantic_vocabulary::CallableContractId,
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
    /// A non-null `address` a native import returned. Its number is a real
    /// host pointer, not an interpreter storage identity, so it carries
    /// its provenance here: the interpreter may store, copy and compare
    /// it with other host addresses and pass it back to native imports,
    /// but refuses arithmetic, casts and comparison against its own
    /// addresses (spec: terminal-psi/boundary_calls.md#host-result-validation).
    HostAddress {
        scalar_type: IntegerType,
        address: u64,
    },
    /// A pure invocation computed NaN without determining a sign or payload.
    /// Copying the value preserves its meaning without creating observable bits.
    UndeterminedNaN(IeeeFloatFormat),
}

impl TerminalScalarValue {
    pub const fn boolean_value(&self) -> Option<bool> {
        match *self {
            Self::UnsizedBoolean(value) | Self::BooleanBits(value, _) => Some(value),
            _ => None,
        }
    }

    pub const fn from_boolean(value: bool, scalar_type: ScalarType) -> Option<Self> {
        match scalar_type {
            ScalarType::UnsizedBoolean => Some(Self::UnsizedBoolean(value)),
            ScalarType::BooleanBits(width) => Some(Self::BooleanBits(value, width)),
            ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
        }
    }

    /// Construct the canonical runtime representation for an exact `BigInt`
    /// belonging to `scalar_type`: compact `Integer` when representable in
    /// `i128`/`u128`, otherwise `WideInteger`.
    pub fn from_integer_big(scalar_type: IntegerType, value: bignum::BigInt) -> Option<Self> {
        if let Some(compact) = scalar_type.compact_literal(&value) {
            return Some(Self::Integer {
                scalar_type,
                value: compact,
            });
        }
        scalar_type.admits_big(&value).then(|| Self::WideInteger {
            scalar_type,
            value: std::sync::Arc::new(value),
        })
    }

    /// Extract the exact mathematical value of any `Integer` or `WideInteger`.
    pub fn integer_big(&self) -> Option<(IntegerType, bignum::BigInt)> {
        match self {
            Self::Integer { scalar_type, value } => {
                Some((*scalar_type, IntegerType::big_from_compact(*value)))
            }
            Self::WideInteger { scalar_type, value } => {
                Some((*scalar_type, value.as_ref().clone()))
            }
            _ => None,
        }
    }

    /// The held descriptor, its declared contract and the call site must all
    /// agree before an indirect call can select a machine.
    pub fn selected_machine(
        &self,
        catalog: &terminal_psi::TerminalCallableCatalog,
        expected: semantic_vocabulary::CallableContractId,
    ) -> Option<semantic_vocabulary::MachineId> {
        let Self::Callable {
            contract,
            descriptor,
        } = *self
        else {
            return None;
        };
        if contract != expected {
            return None;
        }
        catalog.contract(expected)?;
        let selected = catalog.descriptor(descriptor)?;
        (selected.contract == expected).then_some(selected.machine)
    }

    pub fn zero(scalar_type: ScalarType) -> Option<Self> {
        match scalar_type {
            ScalarType::UnsizedBoolean | ScalarType::Callable(_) => None,
            ScalarType::BooleanBits(width) => Some(Self::BooleanBits(false, width)),
            ScalarType::Integer(integer_type) => Some(Self::Integer {
                scalar_type: integer_type,
                value: integer_type.zero(),
            }),
            ScalarType::IeeeFloat(format) => Some(Self::IeeeFloat(match format {
                IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(0),
                IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(0),
            })),
        }
    }

    pub fn satisfies_field(&self, field: &terminal_psi::StructuralFieldType) -> bool {
        if matches!(self, Self::UnsizedBoolean(_)) {
            return false;
        }
        if let Self::Callable { contract, .. } = self {
            return matches!(field, terminal_psi::StructuralFieldType::Scalar(ScalarType::Callable(expected)) if expected == contract);
        }
        if let Self::HostAddress { scalar_type, .. } = self {
            return matches!(field, terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(expected)) if expected == scalar_type);
        }
        if let Self::UndeterminedNaN(format) = self {
            return matches!(field, terminal_psi::StructuralFieldType::IeeeFloat(expected)
                | terminal_psi::StructuralFieldType::Scalar(ScalarType::IeeeFloat(expected))
                if expected == format);
        }
        self.literal()
            .is_some_and(|literal| crate::scalar_field_accepts_literal(field, &literal))
    }

    /// A literal is available only for scalars with an established representation.
    pub fn literal(&self) -> Option<semantic_vocabulary::ScalarTerm> {
        Some(match self {
            Self::UnsizedBoolean(value) | Self::BooleanBits(value, _) => {
                semantic_vocabulary::ScalarTerm::Boolean(*value)
            }
            Self::Integer { scalar_type, value } => semantic_vocabulary::ScalarTerm::Integer {
                scalar_type: *scalar_type,
                value: *value,
            },
            Self::WideInteger { scalar_type, value } => {
                semantic_vocabulary::ScalarTerm::WideInteger {
                    scalar_type: *scalar_type,
                    value: Box::new(value.as_ref().clone()),
                }
            }
            Self::IeeeFloat(value) => semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(*value),
            Self::Callable { .. } | Self::HostAddress { .. } | Self::UndeterminedNaN(_) => {
                return None;
            }
        })
    }

    pub const fn scalar_type(&self) -> ScalarType {
        match *self {
            Self::UnsizedBoolean(_) => ScalarType::UnsizedBoolean,
            Self::BooleanBits(_, width) => ScalarType::BooleanBits(width),
            Self::Integer { scalar_type, .. } | Self::WideInteger { scalar_type, .. } => {
                ScalarType::Integer(scalar_type)
            }
            Self::IeeeFloat(value) => ScalarType::IeeeFloat(value.format()),
            Self::UndeterminedNaN(format) => ScalarType::IeeeFloat(format),
            Self::Callable { contract, .. } => ScalarType::Callable(contract),
            Self::HostAddress { scalar_type, .. } => ScalarType::Integer(scalar_type),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct TerminalStructuralValue {
    pub opaque_identity: u64, // Receiver-supplied identity distinguishing distinct structural roots.
    pub structural_type: StructuralTypeId,
    pub qualifications: Vec<StructuralDomainId>, // Kept sorted and deduplicated by `absorb_qualifications`.
    pub projected_qualifications: Vec<terminal_psi::StructuralPathQualification>,
    pub path: Vec<StructuralPathSegment>,
}

impl TerminalStructuralValue {
    pub fn minted(
        opaque_identity: u64,
        structural_type: StructuralTypeId,
        qualifications: Vec<StructuralDomainId>,
    ) -> Self {
        Self {
            opaque_identity,
            structural_type,
            qualifications,
            projected_qualifications: Vec::new(),
            path: Vec::new(),
        }
    }

    pub fn absorb_qualifications(&mut self, source: &[StructuralDomainId]) {
        for domain in source {
            if !self.qualifications.contains(domain) {
                self.qualifications.push(*domain);
            }
        }
        if self.qualifications.len() > 1 {
            self.qualifications.sort_unstable();
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAccessViewEstablishment {
    pub input: TerminalAccessViewInput,
    pub referent: TerminalStructuralValue,
}
