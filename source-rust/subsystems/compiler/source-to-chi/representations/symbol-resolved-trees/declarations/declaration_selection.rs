// We model Build product declaration selection records (`product.rs`,
// `product_operands.rs`, `build_selection_origin.rs`), authored selection
// exposure/kind tags attached to product operands, and compiler-owned
// `CollectionMeasure` spellings.

// Provenance: unit tests for declaration selection and Build operations live in
// `declaration_selection/tests.rs`.

use semantic_vocabulary::source_selections::ProductTarget;

mod build_selection_origin;
mod product;

pub use build_selection_origin::BuildSelectionOrigin;
pub mod product_operands;

pub use language_core::build_operations::{BuildOperation, ProductOperandRole};
pub use product::{
    BuildSelectionRequest, BuildServiceOperation, CapturedNativeIntent, DescribedProductEntry,
    DescribedProductProvider, DescribedProductSchema, EnumExclusionRequest, ExclusionVocabulary,
    ExecutedBuildSelection, ExecutedEnumExclusion, ExecutedNativeBinding, ExecutedNativeExport,
    ExecutedProductSelection, NativeBindingFormation, NativeBindingSource,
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
}

#[cfg(test)]
mod tests;
