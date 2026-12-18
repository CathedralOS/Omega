// Support module for `numerics`: defines the sealed `Float::meaning32` and
// `Float::meaning64` projection contract identities and projection rules.

use crate::float_semantics::FloatFormat;
#[cfg(test)]
use crate::float_semantics::FloatMeaning;

pub const FLOAT_PROJECTION_CORE_SOURCE: &str = "float_operations.omg";
pub const FLOAT_MEANING_CORE_SOURCE: &str = "float_meaning.omg";
pub const FLOAT_PROJECTION_CATALOG_VERSION: u16 = 1;
pub const FLOAT_MEANING_RESULT_IDENTITY: &str = "toolchain::FloatMeaning";
// @Volatile: domain tag, catalog version, and owner strings must stay in sync
// with the sealed declarations in `float_operations.omg` and `float_meaning.omg`.
const FLOAT_PROJECTION_CONTRACT_DOMAIN: &[u8] = b"psi-float-projection-contract\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct FloatProjectionContractIdentity {
    pub format: u16,          // IEEE binary bit width (32 or 64).
    pub operation: u8,        // Closed catalog ordinal (1 = meaning32, 2 = meaning64).
    pub declaration: u8,      // Rooted-checker declaration tag for the recognized projection.
    pub catalog_version: u16, // Must match `FLOAT_PROJECTION_CATALOG_VERSION`.
    pub commitment: [u8; 32], // Domain-separated digest binding format, tags, and toolchain owner names.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum FloatProjectionOperation {
    Meaning32,
    Meaning64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FloatProjectionRule {
    pub source_format: FloatFormat,
    pub finite_nonzero_is_exact_rational: bool,
    pub preserves_signed_zero: bool,
    pub preserves_signed_infinity: bool,
    pub erases_nan_payload: bool,
}

impl FloatProjectionOperation {
    pub fn contract_identity(self) -> FloatProjectionContractIdentity {
        use std::sync::OnceLock;
        static MEANING32: OnceLock<FloatProjectionContractIdentity> = OnceLock::new();
        static MEANING64: OnceLock<FloatProjectionContractIdentity> = OnceLock::new();
        let slot = match self {
            Self::Meaning32 => &MEANING32,
            Self::Meaning64 => &MEANING64,
        };
        *slot.get_or_init(|| {
            let (format, operation, declaration, operator_identity, source_carrier) = match self {
                Self::Meaning32 => (32_u16, 1_u8, 1_u8, "toolchain::Float::meaning32", "f32"),
                Self::Meaning64 => (64_u16, 2_u8, 2_u8, "toolchain::Float::meaning64", "f64"),
            };
            let mut hasher =
                crate::digest_encoder::DomainDigestEncoder::new(FLOAT_PROJECTION_CONTRACT_DOMAIN);
            hasher.raw(&format.to_le_bytes());
            hasher.byte(operation);
            hasher.byte(declaration);
            hasher.raw(&FLOAT_PROJECTION_CATALOG_VERSION.to_le_bytes());
            for owner in [
                FLOAT_PROJECTION_CORE_SOURCE,
                FLOAT_MEANING_CORE_SOURCE,
                operator_identity,
                "private-contract-free-ordinary-tokenless-one-parameter",
                source_carrier,
                FLOAT_MEANING_RESULT_IDENTITY,
            ] {
                hasher.u64(owner.len() as u64);
                hasher.raw(owner.as_bytes());
            }
            FloatProjectionContractIdentity {
                format,
                operation,
                declaration,
                catalog_version: FLOAT_PROJECTION_CATALOG_VERSION,
                commitment: hasher.finish(),
            }
        })
    }

    #[cfg(test)]
    pub const fn source_namespace(self) -> &'static str {
        "Float"
    }

    pub const fn source_name(self) -> &'static str {
        match self {
            Self::Meaning32 => "meaning32",
            Self::Meaning64 => "meaning64",
        }
    }

    pub fn from_source_identity(namespace: &str, name: &str) -> Option<Self> {
        match (namespace, name) {
            ("Float", "meaning32") => Some(Self::Meaning32),
            ("Float", "meaning64") => Some(Self::Meaning64),
            _ => None,
        }
    }

    pub const fn rule(self) -> FloatProjectionRule {
        FloatProjectionRule {
            source_format: match self {
                Self::Meaning32 => FloatFormat::BINARY32,
                Self::Meaning64 => FloatFormat::BINARY64,
            },
            finite_nonzero_is_exact_rational: true,
            preserves_signed_zero: true,
            preserves_signed_infinity: true,
            erases_nan_payload: true,
        }
    }

    #[cfg(test)]
    pub fn project_f32(self, value: f32) -> Option<FloatMeaning> {
        (self == Self::Meaning32).then(|| FloatMeaning::from_f32(value))
    }

    #[cfg(test)]
    pub fn project_f64(self, value: f64) -> Option<FloatMeaning> {
        (self == Self::Meaning64).then(|| FloatMeaning::from_f64(value))
    }
}

#[cfg(test)]
mod tests;
