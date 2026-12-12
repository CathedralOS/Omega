/*
    Source-issued Build companions retained beside a Terminal Psi program:
    Build bindings, native locators and formations, Build requests, product
    queries, filesystem protocol calls, and standalone Build providers.

    Each companion is bound to the exact custody identity of its Terminal
    program. These are the record shapes; `build_companions` fills them from
    the accepted elaboration.
*/

mod native_locator {
    use semantic_vocabulary::{ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId};
    use std::sync::Arc;

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct TerminalBuildNativeLocator {
        pub structural_type: StructuralTypeId,
        pub kind: TerminalBuildNativeLocatorKind,
        pub shape: Arc<TerminalBuildValueShape>,
    }
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum TerminalBuildNativeLocatorKind {
        ForeignBinding { widths: [u64; 3] },
        ForeignExport { widths: [u64; 3] },
        FunctionFieldBinding,
    }
    #[derive(Debug, Clone, PartialEq, Eq)]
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
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct TerminalBuildValueCase {
        pub id: StructuralCaseId,
        pub name: String,
        pub fields: Vec<TerminalBuildValueField>,
    }
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct TerminalBuildValueField {
        pub id: StructuralFieldId,
        pub name: String,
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalBuildProviderRequirement {
    pub declaration: terminal_psi::NominalDeclarationIdentity,
    pub application: terminal_psi::TerminalIdentityIndex,
    pub boundaries: Vec<BoundaryMachineId>,
}

pub type TerminalBuildSelectionRequest = BuildSelectionRequest<TerminalBuildProviderRequirement>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProviderSelectionOption {
    Target(semantic_vocabulary::source_selections::ProductTarget),
    Mode(semantic_vocabulary::source_selections::CompositionMode),
}

#[derive(Debug, PartialEq, Eq)]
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

#[derive(Debug, PartialEq, Eq)]
pub struct TerminalBuildBindingCall {
    pub site: BuildCallSite,
    pub action: TerminalBuildBindingOperation,
    pub request: TerminalBuildSelectionRequest,
    pub selecting_machine: Option<source_text::SourceSpan>,
    pub static_environment: Option<Arc<ProductStaticEnvironment>>,
    pub operand: Option<TerminalBuildBindingOperand>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct TerminalBuildBindings {
    identity: terminal_codec::TerminalExecutionIdentity,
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

fn validate_companion_sites(
    emitted: &mut [(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
        BoundaryMachineId,
    )],
    sites: &mut [(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
        BoundaryMachineId,
    )],
) -> Result<(), &'static str> {
    if sites.is_empty() {
        return Ok(());
    }
    if emitted.len() > 1 && !emitted.is_sorted() {
        emitted.sort_unstable();
    }
    if sites.len() > 1 {
        if !sites.is_sorted() {
            sites.sort_unstable();
        }
        if sites
            .windows(2)
            .any(|pair| (pair[0].0, pair[0].1) == (pair[1].0, pair[1].1))
        {
            return Err("Build boundary call has duplicate source companions");
        }
    }
    let mut emitted_index = 0usize;
    for site in sites.iter() {
        while emitted_index < emitted.len() && emitted[emitted_index] < *site {
            emitted_index += 1;
        }
        if emitted.get(emitted_index) != Some(site) {
            return Err("Build companion has no exact emitted boundary call");
        }
    }
    Ok(())
}

pub(crate) fn validate_companions(
    artifact: TerminalExecutionView<'_>,
    companions: &super::companions::BuildCompanions,
) -> Result<(), &'static str> {
    let companion_count = companions.bindings.len()
        + companions.queries.len()
        + companions.requests.len()
        + companions.filesystem.len();
    let mut emitted = Vec::new();
    for machine in &artifact.module().machines {
        for operation in machine.operations() {
            if let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = operation.kind {
                if artifact.module().boundary_machine(boundary).is_none() {
                    return Err("Build boundary call has no emitted declaration");
                }
                if companion_count > 0 {
                    emitted.push((machine.id, operation.id, boundary));
                }
            }
        }
    }
    if companion_count == 0 {
        return Ok(());
    }
    let mut sites = Vec::with_capacity(companion_count);
    sites.extend(
        companions
            .bindings
            .iter()
            .map(|call| call.site)
            .chain(companions.queries.iter().map(|call| call.site))
            .chain(companions.requests.iter().map(|call| call.site))
            .chain(companions.filesystem.iter().map(|call| call.site))
            .map(|site| (site.machine, site.operation, site.boundary)),
    );
    validate_companion_sites(&mut emitted, &mut sites)
}

/// Build hosts can read protocol calls only for the program that emitted them.
#[derive(Debug, PartialEq, Eq)]
pub struct BuildProtocolCalls<Call> {
    identity: terminal_codec::TerminalExecutionIdentity,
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
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum TerminalBuildFilesystemOperation {
        ResolveSource,
        ResolveOutput,
        Require,
        CanComplete,
        Complete,
        Fail,
        RequiredPath,
        ReadAll,
        WriteAll,
        CreateDirectory,
        MapDirectory,
        ForwardDirectory,
        OpenFile,
        ReadFile,
        CloseFile,
        MemoryCreate,
        MemoryWrite,
        MemoryRead,
        MemoryIntoView,
        MemoryBorrowView,
        MemoryBorrowMutableView,
        DirectoryView,
    }

    #[derive(Debug, PartialEq, Eq)]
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
        pub path: String,
        pub(crate) identity: String,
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
        path: String,
        package: semantic_vocabulary::PackageKeyIdentity,
        declaration: String,
        requirement: String,
        application: String,
    }

    impl ProducedBuildProvider {
        pub(crate) fn new(
            code: Option<std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>>,
            path: String,
            package: semantic_vocabulary::PackageKeyIdentity,
            declaration: String,
            requirement: String,
            application: String,
        ) -> Self {
            Self {
                code,
                path,
                package,
                declaration,
                requirement,
                application,
            }
        }

        /// Restore a closed provider from the release producer's exact Psi
        /// artifact. The receiving Build still matches the selecting declaration,
        /// requirement, application and every demanded slot before installation.
        pub fn from_distribution(
            code: &psi_authorization::AuthorizedTerminalArtifact,
            path: String,
            package: semantic_vocabulary::PackageKeyIdentity,
            declaration: String,
            requirement: String,
            application: String,
        ) -> Result<Self, String> {
            let module = code.artifact().view().module();
            if !module
                .interfaces
                .provider_candidates
                .iter()
                .any(|candidate| {
                    module
                        .identities
                        .text(candidate.provider_declaration.identity())
                        == Some(declaration.as_str())
                })
            {
                return Err("bundled Psi does not supply the selected declaration".into());
            }
            Ok(Self::new(
                Some(code.shared_artifact().clone()),
                path,
                package,
                declaration,
                requirement,
                application,
            ))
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
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum TerminalBuildQueryOperation {
        Entry,
        Schema,
        Provider,
        SchemaPath,
        ProviderPath,
        Parameter,
        Field,
        Case,
    }

    impl TerminalBuildQueryOperation {
        pub const fn requires_named_source(self) -> bool {
            self.declaration_operation().is_some()
        }

        pub const fn declaration_operation(
            self,
        ) -> Option<crate::declaration_selection::BuildOperation> {
            use crate::declaration_selection::BuildOperation;
            match self {
                Self::Parameter => Some(BuildOperation::ParameterDescription),
                Self::Field => Some(BuildOperation::FieldDescription),
                Self::Case => Some(BuildOperation::CaseDescription),
                _ => None,
            }
        }
    }

    #[derive(Debug, PartialEq, Eq)]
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

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum TerminalBuildRequestOperation {
        /// Send the borrowed bytes to the fixed peer supplied by this invocation.
        SendDatagram,
        ReceiveDatagram,
        /// Launch a granted executable by its canonical logical path.
        LaunchProgram,
        ArtifactOnly,
        InheritNetwork,
        DelegateProgram,
        RemapDirectory,
        PathDependency,
        BundledDependency,
        GitDependency,
        InputBinding,
        AddBinding,
        ExtendReach,
        ExtendWorkspace,
        CopyBytes,
        PrepareDependency,
        ValidateDependency,
        ValidateBinding,
        LogLine,
        ConfigureTestFixture,
        ConfigureTestEngine,
        ConfigureTestTag,
        SandboxWrite,
    }

    impl TerminalBuildRequestOperation {
        pub fn configures_test_group(self) -> bool {
            matches!(
                self,
                Self::ConfigureTestFixture | Self::ConfigureTestEngine | Self::ConfigureTestTag
            )
        }
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct TerminalBuildRequestCall {
        pub site: BuildCallSite,
        pub action: TerminalBuildRequestOperation,
    }

    pub type TerminalBuildRequests = super::BuildProtocolCalls<TerminalBuildRequestCall>;
}

#[cfg(test)]
mod tests {
    use super::build_queries::TerminalBuildQueryOperation;
    use super::build_requests::TerminalBuildRequestOperation;
    use super::validate_companion_sites;
    use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};

    fn site(
        machine: u64,
        operation: u64,
        boundary: u64,
    ) -> (MachineId, OperationId, BoundaryMachineId) {
        (
            MachineId::new(machine).expect("machine id"),
            OperationId::new(operation).expect("operation id"),
            BoundaryMachineId::new(boundary).expect("boundary id"),
        )
    }

    #[test]
    fn validate_companion_sites_accepts_sorted_and_unsorted_subsets() {
        let mut emitted = [site(2, 5, 10), site(1, 2, 8), site(2, 1, 9)];
        let mut sites = [site(2, 5, 10), site(1, 2, 8)];
        assert_eq!(validate_companion_sites(&mut emitted, &mut sites), Ok(()));
        assert_eq!(validate_companion_sites(&mut emitted, &mut []), Ok(()));
    }

    #[test]
    fn validate_companion_sites_rejects_duplicate_machine_op_and_missing_emitted() {
        let mut emitted = [site(1, 2, 8), site(1, 3, 9)];
        let mut duplicate = [site(1, 2, 8), site(1, 2, 9)];
        assert_eq!(
            validate_companion_sites(&mut emitted, &mut duplicate),
            Err("Build boundary call has duplicate source companions")
        );

        let mut missing = [site(1, 2, 8), site(1, 3, 99)];
        assert_eq!(
            validate_companion_sites(&mut emitted, &mut missing),
            Err("Build companion has no exact emitted boundary call")
        );
    }

    #[test]
    fn query_and_request_operation_classifiers_match_declared_roles() {
        assert!(TerminalBuildQueryOperation::Parameter.requires_named_source());
        assert!(TerminalBuildQueryOperation::Field.requires_named_source());
        assert!(TerminalBuildQueryOperation::Case.requires_named_source());
        assert!(!TerminalBuildQueryOperation::Entry.requires_named_source());
        assert!(!TerminalBuildQueryOperation::Provider.requires_named_source());

        assert!(TerminalBuildRequestOperation::ConfigureTestFixture.configures_test_group());
        assert!(TerminalBuildRequestOperation::ConfigureTestEngine.configures_test_group());
        assert!(TerminalBuildRequestOperation::ConfigureTestTag.configures_test_group());
        assert!(!TerminalBuildRequestOperation::LaunchProgram.configures_test_group());
        assert!(!TerminalBuildRequestOperation::SandboxWrite.configures_test_group());
    }
}
