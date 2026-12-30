// We define the dense `NonZeroU64`-backed `semantic_id!` family of typed
// identifiers (machines, blocks, edges, operations, values, places, claims,
// obligations, contracts, services, structural types, domains, calling
// signatures, and verifier coordinates) shared across Psi and Omega, along with
// `InvocationSite`, `CallingAbiIdentity`, and `WorkScheduleIdentity`. Wrapping
// `NonZeroU64` reserves `0` as invalid and gives `Option<Id>` an 8-byte niche;
// `ScalarQualificationSetId` is the deliberate exception where `0` denotes the
// empty set.

// These types are opaque numeric coordinates and nominal hashes only. Dense
// indexed storage tables live in `arena` (via `arena::NumericId`), and package
// key digests are owned by `source_provenance`.

// Non-zero sentinel tests for `WorkScheduleIdentity` and `PackageKeyIdentity`
// live in `tests.rs`.

use std::fmt;
use std::num::NonZeroU32;
use std::num::NonZeroU64;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum BoundaryRequirementKind {
    Machine,
    Trait,
    Operator,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum ExternalCompletionKind {
    ProcessExit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum InvocationSite {
    Operation(OperationId),
    ExternalCompletion(EdgeId),
    InvokeNoNormal(EdgeId),
    Cleanup { edge: EdgeId, action_ordinal: u32 },
}

impl InvocationSite {
    // @Volatile: tag bytes 0..=3 are part of the canonical invocation-site identity
    // encoding; `Cleanup` carries both an edge and an action ordinal, so
    // `from_tagged_identity` only decodes the single-`u64` variants (0..=2).
    pub fn encode_identity(self, bytes: &mut Vec<u8>) {
        if let Self::Cleanup {
            edge,
            action_ordinal,
        } = self
        {
            bytes.push(3);
            crate::codec_bytes::push_encoded(bytes, edge.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, action_ordinal.to_le_bytes());
            return;
        }
        let (tag, identity) = match self {
            Self::Operation(operation) => (0, operation.get()),
            Self::ExternalCompletion(edge) => (1, edge.get()),
            Self::InvokeNoNormal(edge) => (2, edge.get()),
            Self::Cleanup { .. } => unreachable!("cleanup uses its edge and action ordinal"),
        };
        bytes.push(tag);
        crate::codec_bytes::push_encoded(bytes, identity.to_le_bytes());
    }

    pub fn from_tagged_identity(tag: u8, identity: u64) -> Option<Self> {
        match tag {
            0 => OperationId::new(identity).map(Self::Operation),
            1 => EdgeId::new(identity).map(Self::ExternalCompletion),
            2 => EdgeId::new(identity).map(Self::InvokeNoNormal),
            _ => None,
        }
    }

    pub const fn operation(self) -> Option<OperationId> {
        match self {
            Self::Operation(operation) => Some(operation),
            Self::ExternalCompletion(_) | Self::InvokeNoNormal(_) | Self::Cleanup { .. } => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CallableInvocationSite {
    Invocation(InvocationSite),
    CleanupAction { edge: EdgeId, action_ordinal: u32 },
}

impl CallableInvocationSite {
    pub fn operation(self) -> Option<OperationId> {
        match self {
            Self::Invocation(site) => site.operation(),
            Self::CleanupAction { .. } => None,
        }
    }
}

impl From<OperationId> for InvocationSite {
    fn from(operation: OperationId) -> Self {
        Self::Operation(operation)
    }
}

impl fmt::Display for InvocationSite {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Operation(operation) => write!(formatter, "operation {operation}"),
            Self::ExternalCompletion(edge) => write!(formatter, "completion edge {edge}"),
            Self::InvokeNoNormal(edge) => write!(formatter, "no-normal invocation edge {edge}"),
            Self::Cleanup {
                edge,
                action_ordinal,
            } => {
                write!(formatter, "cleanup action {action_ordinal} on edge {edge}")
            }
        }
    }
}

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub enum BoundaryCompletion {
    #[default]
    NormalReturn,
    External(ExternalCompletionKind),
}

pub use source_provenance::PackageKeyIdentity;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct WorkScheduleIdentity(NonZeroU32);

impl WorkScheduleIdentity {
    pub const fn new(marker: u32) -> Option<Self> {
        match NonZeroU32::new(marker) {
            Some(marker) => Some(Self(marker)),
            None => None,
        }
    }

    pub const fn marker(self) -> u32 {
        self.0.get()
    }
}

macro_rules! semantic_id {
    (@constructor) => {
        pub fn new(raw: u64) -> Option<Self> {
            NonZeroU64::new(raw).map(Self)
        }
    };
    (@constructor const) => {
        pub const fn new(raw: u64) -> Option<Self> {
            match NonZeroU64::new(raw) {
                Some(value) => Some(Self::from_nonzero(value)),
                None => None,
            }
        }

        pub const fn from_nonzero(value: NonZeroU64) -> Self {
            Self(value)
        }
    };
    ($name:ident, $description:literal $(, $mode:ident)?) => {
        #[doc = $description]
        #[derive(
            Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
        )]
        pub struct $name(NonZeroU64);

        impl $name {
            semantic_id!(@constructor $($mode)?);

            pub const fn get(self) -> u64 {
                self.0.get()
            }
        }

        impl arena::NumericId for $name {
            fn new(raw: u64) -> Option<Self> {
                $name::new(raw)
            }

            fn get(self) -> u64 {
                $name::get(self)
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(formatter, "{}", self.0)
            }
        }
    };
}

semantic_id!(
    SelectionDeclarationId,
    "One declaration in a source selection companion."
);
semantic_id!(
    SelectionQuestionId,
    "One exact source declaration-selection occurrence."
);
semantic_id!(ValueId, "Stable identity of one terminal-Psi value.", const);
semantic_id!(
    ScalarApplicationId,
    "Stable identity of one target-dependent scalar application in terminal Psi."
);
impl ValueId {
    pub const FIRST: Self = Self(NonZeroU64::MIN);
}
semantic_id!(
    ScalarDomainId,
    "Stable identity of one scalar qualification domain in terminal Psi."
);

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct ScalarQualificationSetId(u64);

impl ScalarQualificationSetId {
    pub const ZERO: Self = Self(0);

    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }
    pub const fn get(self) -> u64 {
        self.0
    }
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}
semantic_id!(
    StructuralTypeId,
    "Stable identity of one concrete instantiated structural type in terminal Psi."
);
semantic_id!(
    StructuralFieldId,
    "Stable identity of one ordered field in a terminal-Psi structural type."
);
semantic_id!(
    StructuralCaseId,
    "Stable identity of one ordered case in a terminal-Psi structural sum type."
);
semantic_id!(
    StructuralDomainId,
    "Stable identity of one structural qualification domain in terminal Psi."
);
semantic_id!(
    DomainSemanticId,
    "Source-handle-free identity of one semantic qualification domain."
);
semantic_id!(
    ServiceId,
    "Stable identity of one boundary-service declaration in terminal Psi."
);
semantic_id!(
    BoundaryMachineId,
    "Stable identity of one target-neutral boundary-machine declaration in terminal Psi."
);
semantic_id!(MachineId, "Stable identity of one terminal-Psi machine.");
semantic_id!(
    CallingSignatureId,
    "Nominal coordinate of one declaration ABI application, independently of callback selection."
);

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CallingDeclarationOwner {
    BoundaryTrait,
    TopLevelRequirement,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum CallingOperandKind {
    Type,
    Const,
    Value,
    Machine,
    Implementation,
    Proposition,
    Proof,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct CallingStaticOperand {
    pub ordinal: u32,
    pub kind: CallingOperandKind,
    pub identity: std::sync::Arc<str>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct CallingAbiIdentity {
    pub requirement_identity: std::sync::Arc<str>,
    pub declaring_application: std::sync::Arc<str>,
    pub operands: Vec<CallingStaticOperand>,
}

impl CallingAbiIdentity {
    pub fn id(&self) -> CallingSignatureId {
        CallingSignatureId::for_application(
            &self.requirement_identity,
            &self.declaring_application,
            self.operands
                .iter()
                .map(|operand| (operand.ordinal, operand.kind, operand.identity.as_ref())),
        )
    }

    pub fn validate(&self) -> Result<(), &'static str> {
        if self.requirement_identity.is_empty() || self.declaring_application.is_empty() {
            return Err("declaration ABI key has an empty requirement or declaring application");
        }
        for (position, operand) in self.operands.iter().enumerate() {
            if operand.identity.is_empty()
                || position > 0 && self.operands[position - 1].ordinal >= operand.ordinal
            {
                return Err(
                    "declaration ABI key has an empty operand or unordered formal ordinals",
                );
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct CallingGenericFormal {
    pub ordinal: u32,
    pub kind: CallingOperandKind,
    pub callback: Option<crate::StaticMachineBinderId>,
}

impl CallingSignatureId {
    pub fn for_application(
        requirement: &str,
        declaring_application: &str,
        operands: impl IntoIterator<Item = (u32, CallingOperandKind, impl AsRef<str>)>,
    ) -> Self {
        let mut hash = wire::fnv1a::Fnv1a::new();
        // @Volatile: changing this domain tag or operand kind tag numbering alters
        // nominal ABI fingerprints across compiled artifacts.
        hash.bytes_framed(b"omega.declaration-abi-application.v1");
        hash.bytes_framed(requirement.as_bytes());
        hash.bytes_framed(declaring_application.as_bytes());
        for (ordinal, kind, identity) in operands {
            hash.bytes_framed(&ordinal.to_le_bytes());
            let tag = match kind {
                CallingOperandKind::Type => 0,
                CallingOperandKind::Const => 1,
                CallingOperandKind::Value => 2,
                CallingOperandKind::Machine => 3,
                CallingOperandKind::Implementation => 4,
                CallingOperandKind::Proposition => 5,
                CallingOperandKind::Proof => 6,
            };
            hash.bytes_framed(&[tag]);
            hash.bytes_framed(identity.as_ref().as_bytes());
        }
        // Map a zero FNV-1a hash to `1` (`NonZeroU64::MIN`) so every hashed
        // application produces a valid non-zero `CallingSignatureId`.
        Self(match NonZeroU64::new(hash.finish()) {
            Some(value) => value,
            None => NonZeroU64::MIN,
        })
    }
}
semantic_id!(BlockId, "Stable identity of one terminal-Psi block.");
semantic_id!(
    PlaceId,
    "Stable identity of one terminal-Psi structural place."
);
semantic_id!(
    ClaimId,
    "Stable machine-local identity of one owned claim in a terminal-Psi claim frontier."
);
semantic_id!(
    ContentDomainId,
    "Stable identity of one exact content-bearing semantic domain."
);
semantic_id!(
    OperationId,
    "Stable identity of one terminal-Psi operation.",
    const
);
semantic_id!(
    SuspensionCrossingId,
    "Stable source-free identity of one checked suspension crossing."
);
semantic_id!(
    EdgeId,
    "Stable identity of one terminal-Psi control-flow edge.",
    const
);
semantic_id!(
    PropositionId,
    "Stable identity of one proposition in a terminal-Psi semantic module."
);
semantic_id!(
    EvidenceTermId,
    "Stable identity of one erased evidence term in a terminal-Psi semantic module."
);
semantic_id!(
    ContractId,
    "Stable identity of one author contract in a terminal-Psi semantic module."
);
semantic_id!(
    CallableContractId,
    "Identity of one complete structural callable contract in a semantic module."
);
semantic_id!(
    MachineDescriptorId,
    "Identity of one checked closed machine application retained as a callable value."
);
semantic_id!(
    ObligationId,
    "Stable identity of one verifier-reconstructed obligation.",
    const
);
semantic_id!(
    RecursiveComponentId,
    "Stable semantic identity of one verifier-reconstructed recursive component."
);
semantic_id!(
    CycleComponentId,
    "Stable semantic identity of one verifier-derived runtime control component."
);
semantic_id!(
    RankingRelationId,
    "Stable semantic identity of one verifier-reconstructed ranking relation."
);
semantic_id!(
    AdmissionSiteId,
    "Stable identity of one semantic-module-authorized admission site."
);
semantic_id!(
    EvidenceIdentity,
    "Stable identity of proof, provider, or admission evidence outside semantic identity."
);
semantic_id!(
    ProfileDecisionId,
    "Stable identity of an installation profile's acceptance decision."
);

#[cfg(test)]
mod tests;
