// Defines custody-gated Build companion records (bindings, native locators, queries, requests, filesystem calls, and standalone providers) for the `build` module.

mod native_locator {
    use semantic_vocabulary::{ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId};
    use std::sync::Arc;

    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct TerminalBuildNativeLocator {
        pub structural_type: StructuralTypeId,
        pub kind: TerminalBuildNativeLocatorKind,
        pub shape: Arc<TerminalBuildValueShape>,
    }
    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub enum TerminalBuildNativeLocatorKind {
        ForeignBinding { widths: [u64; 3] },
        ForeignExport { widths: [u64; 3] },
        FunctionFieldBinding,
    }
    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub enum TerminalBuildValueShape {
        Scalar(ScalarType),
        Array {
            length: u64,
            element: Arc<Self>,
        },
        Sum {
            cases: Vec<TerminalBuildValueCase>,
        },
        Bytes,
        Record {
            fields: Vec<TerminalBuildValueField>,
        },
    }
    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct TerminalBuildValueCase {
        pub id: StructuralCaseId,
        pub name: Arc<str>,
        pub fields: Vec<TerminalBuildValueField>,
    }
    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct TerminalBuildValueField {
        pub id: StructuralFieldId,
        pub name: Arc<str>,
        pub shape: Arc<TerminalBuildValueShape>,
    }
}
pub use native_locator::{
    TerminalBuildNativeLocator, TerminalBuildNativeLocatorKind, TerminalBuildValueCase,
    TerminalBuildValueField, TerminalBuildValueShape,
};

use crate::TerminalBuildQueryCall;
use crate::declaration_selection::BuildSelectionRequest;
use crate::declaration_selection::NativeBindingFormation;
use crate::declaration_selection::ProductDeclarationRequest;
use crate::declaration_selection::product_operands::ProductStaticEnvironment;
use semantic_vocabulary::BoundaryMachineId;
use semantic_vocabulary::source_selections::BuildCallSite;
use std::sync::Arc;
use terminal_codec::TerminalExecutionView;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TerminalBuildProviderRequirement {
    pub declaration: terminal_psi::NominalDeclarationIdentity,
    pub application: terminal_psi::TerminalIdentityIndex,
    pub boundaries: Vec<BoundaryMachineId>,
}

pub type TerminalBuildSelectionRequest = BuildSelectionRequest<TerminalBuildProviderRequirement>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum TerminalBuildBindingOperation {
    AwaitProvider,
    DescribeService,
    EnableUnsafe,
    Prepare,
    PrepareTests, // A group selection prepared on the original tests facet.
    Bind,
    BindNative,
    ExportNative,
    Select,
    SelectProvider,
    SelectProviderOption,
    RegisterTestGroup,
    Exclude,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ProviderSelectionOption {
    Target(semantic_vocabulary::source_selections::ProductTarget),
    Mode(semantic_vocabulary::source_selections::CompositionMode),
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum TerminalBuildBindingOperand {
    NativeLocator(TerminalBuildNativeLocator),
    ProviderOption {
        structural_type: semantic_vocabulary::StructuralTypeId,
        cases: Vec<(
            semantic_vocabulary::StructuralCaseId,
            ProviderSelectionOption,
        )>,
    },
    /// The checked referent of a group operand. Its Build activation verifies the presented loan.
    TestGroup {
        referent: semantic_vocabulary::StructuralTypeId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TerminalBuildBindingCall {
    pub site: BuildCallSite,
    pub action: TerminalBuildBindingOperation,
    pub request: TerminalBuildSelectionRequest,
    pub selecting_machine: Option<source_text::SourceSpan>, // Authoring machine span; required for `BindNative` formations.
    pub static_environment: Option<Arc<ProductStaticEnvironment>>,
    pub operand: Option<TerminalBuildBindingOperand>,
}

// :CustodyIdentityGate
// Companion tables are keyed to the exact `TerminalExecutionIdentity` of the
// published program that emitted them. Every accessor checks the caller's
// `TerminalExecutionView` against `identity` and returns `None` on mismatch so
// a Build host cannot accidentally pair one program's protocol calls with
// another program's code.
#[derive(Debug, PartialEq, Eq)]
pub struct TerminalBuildBindings {
    identity: terminal_codec::TerminalExecutionIdentity, // :CustodyIdentityGate
    calls: Arc<[TerminalBuildBindingCall]>,
    queries: Arc<[TerminalBuildQueryCall]>,
    declarations: Arc<[Arc<ProductDeclarationRequest>]>,
    native_formations: Arc<[NativeBindingFormation]>,
}

impl TerminalBuildBindings {
    pub fn queries_for(
        &self,
        artifact: TerminalExecutionView<'_>,
    ) -> Option<&Arc<[TerminalBuildQueryCall]>> {
        (self.identity == artifact.custody_identity()).then_some(&self.queries)
    }
    pub fn calls_for(
        &self,
        artifact: TerminalExecutionView<'_>,
    ) -> Option<&Arc<[TerminalBuildBindingCall]>> {
        (self.identity == artifact.custody_identity()).then_some(&self.calls)
    }

    pub fn declarations_for(
        &self,
        artifact: TerminalExecutionView<'_>,
    ) -> Option<&Arc<[Arc<ProductDeclarationRequest>]>> {
        (self.identity == artifact.custody_identity()).then_some(&self.declarations)
    }

    pub fn native_formations_for(
        &self,
        artifact: TerminalExecutionView<'_>,
    ) -> Option<&Arc<[NativeBindingFormation]>> {
        (self.identity == artifact.custody_identity()).then_some(&self.native_formations)
    }

    pub(crate) fn new(
        artifact: TerminalExecutionView<'_>,
        calls: impl Into<Arc<[TerminalBuildBindingCall]>>,
        declarations: impl Into<Arc<[Arc<ProductDeclarationRequest>]>>,
        queries: impl Into<Arc<[TerminalBuildQueryCall]>>,
        native_formations: impl Into<Arc<[NativeBindingFormation]>>,
    ) -> Self {
        Self {
            identity: artifact.custody_identity(),
            calls: calls.into(),
            queries: queries.into(),
            declarations: declarations.into(),
            native_formations: native_formations.into(),
        }
    }
}

/// Build hosts can read protocol calls only for the program that emitted them.
#[derive(Debug, PartialEq, Eq)]
pub struct BuildProtocolCalls<Call> {
    identity: terminal_codec::TerminalExecutionIdentity, // :CustodyIdentityGate
    calls: Arc<[Call]>,
}

impl<Call> BuildProtocolCalls<Call> {
    pub fn calls_for(&self, artifact: TerminalExecutionView<'_>) -> Option<&Arc<[Call]>> {
        (self.identity == artifact.custody_identity()).then_some(&self.calls)
    }

    pub(crate) fn new(artifact: TerminalExecutionView<'_>, calls: impl Into<Arc<[Call]>>) -> Self {
        Self {
            identity: artifact.custody_identity(),
            calls: calls.into(),
        }
    }
}

pub(crate) mod build_filesystem {
    pub use terminal_check_tables::program::TerminalBuildFilesystemOperation;

    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct TerminalBuildFilesystemCall {
        pub site: semantic_vocabulary::source_selections::BuildCallSite,
        pub action: TerminalBuildFilesystemOperation,
    }

    pub type TerminalBuildFilesystem = super::BuildProtocolCalls<TerminalBuildFilesystemCall>;
}

pub(crate) mod build_provider {
    /// The declaration selected at a readiness operand in its author's Build scope.
    pub struct BuildProviderDeclaration {
        pub package: semantic_vocabulary::PackageKeyIdentity,
        pub path: std::sync::Arc<str>,
        pub(crate) identity: std::sync::Arc<str>,
    }

    impl BuildProviderDeclaration {
        pub fn matches(&self, provider: &ProducedBuildProvider) -> bool {
            self.package == provider.package
                && self.path == provider.path
                && self.identity == provider.declaration
        }
    }

    #[derive(Clone)]
    pub struct ProducedBuildProvider {
        code: Option<std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>>,
        path: std::sync::Arc<str>,
        package: semantic_vocabulary::PackageKeyIdentity,
        declaration: std::sync::Arc<str>,
        requirement: std::sync::Arc<str>,
        application: std::sync::Arc<str>,
    }

    impl ProducedBuildProvider {
        pub fn new(
            code: Option<std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>>,
            path: String,
            package: semantic_vocabulary::PackageKeyIdentity,
            declaration: String,
            requirement: String,
            application: String,
        ) -> Self {
            Self {
                code,
                path: path.into(),
                package,
                declaration: declaration.into(),
                requirement: requirement.into(),
                application: application.into(),
            }
        }

        pub fn artifact(
            &self,
        ) -> Option<&std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>> {
            self.code.as_ref()
        }
        pub fn path(&self) -> &str {
            &self.path
        }
        pub fn package(&self) -> semantic_vocabulary::PackageKeyIdentity {
            self.package
        }
        pub fn declaration(&self) -> &str {
            &self.declaration
        }
        pub fn requirement(&self) -> &str {
            &self.requirement
        }
        pub fn application(&self) -> &str {
            &self.application
        }
    }
}

pub(crate) mod build_queries {
    pub use terminal_check_tables::program::TerminalBuildQueryOperation;

    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct TerminalBuildQueryCall {
        pub site: semantic_vocabulary::source_selections::BuildCallSite,
        pub action: TerminalBuildQueryOperation,
        pub occurrence: source_text::SourceSpan,
        pub request:
            Option<std::sync::Arc<crate::declaration_selection::ProductDeclarationRequest>>,
        pub selecting_machine: Option<source_text::SourceSpan>,
        pub static_environment: Option<
            std::sync::Arc<
                crate::declaration_selection::product_operands::ProductStaticEnvironment,
            >,
        >,
        pub result_shape: Option<std::sync::Arc<super::TerminalBuildValueShape>>,
    }
}

pub(crate) mod build_requests {

    pub use semantic_vocabulary::source_selections::BuildCallSite;

    pub use terminal_check_tables::program::BuildRequestOperation as TerminalBuildRequestOperation;

    #[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
    pub struct TerminalBuildRequestCall {
        pub site: BuildCallSite,
        pub action: TerminalBuildRequestOperation,
    }

    pub type TerminalBuildRequests = super::BuildProtocolCalls<TerminalBuildRequestCall>;
}
