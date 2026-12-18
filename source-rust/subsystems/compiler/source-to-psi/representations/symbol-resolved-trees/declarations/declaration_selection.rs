// We model how authored syntax sites resolve to concrete declarations,
// compiler intrinsics, or deferred late-bound checks
// (`AuthoredDeclarationSelectionTarget`, `AuthoredDeclarationSelectionKind`,
// `AuthoredDeclarationSelectionIntrinsic`, `AuthoredDeclarationSelectionLateBinding`),
// and expose the Build product selection records in `product.rs`,
// `product_operands.rs`, and `build_selection_origin.rs`.
//
// `ResolvedAuthoredDeclarationSelection::new` rejects invalid sentinel
// `SymbolHandle`s at construction so downstream stages can rely on every
// `Resolved` selection carrying a valid handle.

// Provenance: unit tests for declaration selection and operand graphs live in
// `declaration_selection/tests.rs`.

use semantic_vocabulary::source_selections::ProductTarget;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct ResolvedAuthoredCallBinding {
    pub selected: SymbolHandle,
    pub original: SymbolHandle,
}

mod build_selection_origin;

mod product;
pub use build_selection_origin::BuildSelectionOrigin;
pub mod product_operands;

pub use product::{
    BuildSelectionRequest, BuildServiceOperation, DescribedProductEntry, DescribedProductProvider,
    DescribedProductSchema, EnumExclusionRequest, ExclusionVocabulary, ExecutedBuildSelection,
    ExecutedEnumExclusion, ExecutedNativeBinding, ExecutedNativeExport, ExecutedProductSelection,
    ProductDeclarationOperand, ProductDeclarationRequest, ProductEntryBinding,
    ProviderReadinessRequest, RootBindingOperand, RootBindingRequest, RootBindingSelection,
    TestEnginePolicy, TestEngineSelection, TestExpectations, TestFileExpectation,
    TestGroupConfiguration, TestInvocationInputs, TestTargetEngines,
};

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, record_storage::Record)]
pub enum AuthoredDeclarationSelectionExposure {
    #[default]
    PrivateImplementation,
    PublicInterface,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum AuthoredDeclarationSelectionKind {
    TypeReference,
    StaticPathSegment,
    MemberAccess,
    StructLiteralType,
    StructLiteralCase,
    StructLiteralField,
    CaseReference,
    CaseMembership,
    DomainMembership,
    DomainCleanupSelection,
    Call,
    StaticArgument,
    Operator,
    Conformance,
    /// A checked product request supplies a concrete callable. Its source
    /// coordinate is the request that selected it.
    InstalledStaticArgument,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AuthoredDeclarationSelectionLateBinding {
    CheckedStaticPathSegment,
    CheckedMember,
    CheckedStructLiteralType,
    CheckedStructLiteralCase,
    CheckedStructLiteralField,
    CheckedCaseMembership,
    CheckedDomainMembership,
    CheckedCall,
    CheckedStaticArgument,
    CheckedOperator,
    CheckedConformance,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct ResolvedAuthoredDeclarationSelection {
    selected_symbol: SymbolHandle, // Guaranteed valid (`is_valid() == true`) by `new`.
}

impl ResolvedAuthoredDeclarationSelection {
    pub fn new(selected_symbol: SymbolHandle) -> Option<Self> {
        selected_symbol
            .is_valid()
            .then_some(Self { selected_symbol })
    }

    pub fn selected_symbol(self) -> SymbolHandle {
        self.selected_symbol
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AuthoredDeclarationSelectionTarget {
    Resolved(ResolvedAuthoredDeclarationSelection),
    Intrinsic(AuthoredDeclarationSelectionIntrinsic),
    LateBound(AuthoredDeclarationSelectionLateBinding),
}

impl AuthoredDeclarationSelectionTarget {
    pub fn as_resolved(&self) -> Option<&ResolvedAuthoredDeclarationSelection> {
        let AuthoredDeclarationSelectionTarget::Resolved(resolved) = self else {
            return None;
        };
        Some(resolved)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CollectionMeasure {
    Length,
    Capacity,
}

impl CollectionMeasure {
    pub const ALL: [Self; 2] = [Self::Length, Self::Capacity];

    pub const fn authored_spelling(self) -> &'static str {
        match self {
            Self::Length => "length",
            Self::Capacity => "capacity",
        }
    }

    pub fn from_authored_spelling(spelling: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|measure| measure.authored_spelling() == spelling)
    }

    pub const fn intrinsic(self) -> AuthoredDeclarationSelectionIntrinsic {
        match self {
            Self::Length => AuthoredDeclarationSelectionIntrinsic::CollectionLength,
            Self::Capacity => AuthoredDeclarationSelectionIntrinsic::CollectionCapacity,
        }
    }
}

pub use language_core::build_operations::{BuildOperation, ProductOperandRole};

pub fn is_unresolved_provider_selection_call(
    target: &str,
    target_symbol: symbols::SymbolHandle,
) -> bool {
    BuildOperation::from_call_target(target) == Some(BuildOperation::ProviderSelection)
        && !target_symbol.is_valid()
}

impl From<BuildOperation> for AuthoredDeclarationSelectionIntrinsic {
    fn from(operation: BuildOperation) -> Self {
        match operation {
            BuildOperation::ParameterDescription => Self::BuildParameterDescription,
            BuildOperation::FieldDescription => Self::BuildFieldDescription,
            BuildOperation::CaseDescription => Self::BuildCaseDescription,
            BuildOperation::ServiceDescription => Self::BuildServiceDescription,
            BuildOperation::EnableUnsafe => Self::BuildEnableUnsafe,
            BuildOperation::NativeBinding => Self::BuildNativeBinding,
            BuildOperation::NativeExport => Self::BuildNativeExport,
            BuildOperation::ProviderReadiness => Self::BuildProviderReadiness,
            BuildOperation::ProviderSelection => Self::BuildProviderSelection,
            BuildOperation::ProviderExport => Self::BuildProviderExport,
            BuildOperation::RepresentationSelection => Self::BuildRepresentationSelection,
            BuildOperation::ServiceExclusion => Self::BuildServiceExclusion,
            BuildOperation::ServiceAudit => Self::BuildServiceAudit,
            BuildOperation::OptimizationSelection => Self::BuildOptimizationSelection,
            BuildOperation::OptimizationReportRequest => Self::BuildOptimizationReportRequest,
            BuildOperation::BoundaryAcceptance => Self::BuildBoundaryAcceptance,
            BuildOperation::WireCompatibilityRequest => Self::BuildWireCompatibilityRequest,
            BuildOperation::LogWriteLine => Self::BuildLogWriteLine,
            BuildOperation::TestGroupRegistration => Self::BuildTestGroupRegistration,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AuthoredDeclarationSelectionIntrinsic {
    BuildNativeBinding,
    BuildNativeExport,
    BuildProviderReadiness,
    BuildServiceDescription,
    BuildEnableUnsafe,
    BuiltinOperator,
    CollectionLength,
    CollectionCapacity,
    ByteSequencePredicate(language_core::byte_predicates::ByteSequencePredicate),
    StorageAddress,
    BuildProviderSelection,
    BuildProviderExport,
    BuildRepresentationSelection,
    BuildServiceExclusion,
    BuildServiceAudit,
    BuildTestGroupRegistration,
    BuildOptimizationSelection,
    BuildOptimizationReportRequest,
    BuildBoundaryAcceptance,
    BuildWireCompatibilityRequest,
    WireCompatibilityFact(semantic_vocabulary::source_selections::WireCompatibilityFact),
    BuildLogWriteLine,
    ProofView,
    QuotientDefine,
    QuotientLift,
    BuildParameterDescription,
    BuildFieldDescription,
    BuildCaseDescription,
    CoreIntegerOperator(numerics::intrinsics::CoreIntegerOperatorSignature),
    AtomicCellOperation(language_core::atomic::AtomicCellMember),
}

pub use product::{CapturedNativeIntent, NativeBindingFormation, NativeBindingSource};

#[cfg(test)]
mod tests;
