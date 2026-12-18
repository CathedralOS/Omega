// Compiler intrinsic execution tags, installation reach bounds, provider grant selectors, family coverage, and boundary application argument types.

use super::super::signatures::PackageReviewTypeIdentity;
use crate::record::PackageReviewServiceIdentity;
use crate::record::accessors::field_projection_accessors;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackageReviewCompilerIntrinsicExecution {
    AccessLifecycle(terminal_psi::TerminalAccessLifecycleOperation),
    EmptyRunRelease,
    StaticInterrupt(language_core::static_interrupts::StaticInterruptOperation),
    HostedExitProcessI32,
    HostedWriteByteI32,
    ProgramImageRetainedSuffixStart,
    ProgramStorageEntry,
    TaskRegisterActivate,
    TaskRegisterRead,
    SegmentReload(terminal_psi::SegmentReload),
    SegmentRead(terminal_psi::SegmentRegister),
    AccessorScalarAccess {
        contract: [u8; 32],
        placement_commitment: [u8; 32],
        access_slot: u32,
        operation: native_intrinsics::CompilerAccessorScalarOperation,
    },
    BuiltinFunction(symbols::BuiltinFunction),
    PrimitiveFloatBinary {
        operation: native_intrinsics::CompilerPrimitiveFloatBinaryOperation,
        format: numeric_literals::FloatFormat,
    },
    // Retains the authored integer comparison token on a fixed-width operand
    // type, with any swapped or negated Terminal emission folded back into `operation`.
    PrimitiveIntegerComparison {
        operation: native_intrinsics::CompilerPrimitiveIntegerComparisonOperation,
        integer_type: native_intrinsics::CompilerNumericType,
    },
    NamedFloatNegation(numeric_literals::FloatFormat),
    NamedFloatConversion {
        source: native_intrinsics::CompilerNumericType,
        target: native_intrinsics::CompilerNumericType,
        domain: numerics::arithmetic::ArithmeticDomain,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageReviewSelectedInstallationReach {
    pub upper_bound: Vec<PackageReviewServiceIdentity>, // Strictly sorted superset of `resolved`.
    pub resolved: Vec<PackageReviewServiceIdentity>,    // Strictly sorted subset of `upper_bound`.
}

impl PackageReviewSelectedInstallationReach {
    field_projection_accessors!(sliced upper_bound: &[PackageReviewServiceIdentity]);
    field_projection_accessors!(sliced resolved: &[PackageReviewServiceIdentity]);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewProviderGrantSelectorKind {
    PlanName,
    ProviderSlot,
    /// The Build selected the provider declaration and these exact static arguments.
    ProviderApplication(Option<String>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewProviderSelectionAuthority {
    BuildOverride,
    TargetDefault,
}

// Closed coverage for an atomic boundary-operator family; concrete closed
// applications are tracked separately in `PackagePolicyBoundaryApplications::realizations`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewProviderFamilyCoverage {
    CompleteDeclarationFamily,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewBoundaryApplication {
    Empty,
    Exact(Vec<PackageReviewBoundaryApplicationArgument>), // Non-empty, declaration-ordered by `binder_ordinal`.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewBoundaryApplicationArgument {
    Type {
        binder_ordinal: u32,
        type_identity: PackageReviewTypeIdentity,
    },
    Const {
        binder_ordinal: u32,
        declared_carrier: PackageReviewTypeIdentity,
        value_type: String,
        value_encoding: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewSymbolicBoundaryApplicationArgument {
    TypeBinder {
        requirement_binder_ordinal: u32,
        producer_binder_ordinal: u32,
    },
}
