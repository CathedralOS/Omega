// Support module for `declaration_selection`: Build selection requests,
// executed selection records, test group configurations, and native binding
// formation types for Product targets.

use super::{BuildOperation, ProductOperandRole};
use semantic_vocabulary::source_selections::{
    CompositionMode, NativeBindingProducer, ProductTarget,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BuildServiceOperation {
    Describe,
    EnableUnsafe(language_core::core_vocabulary::UnsafeAtom),
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum BuildSelectionRequest<Requirement> {
    ProviderReadiness(ProviderReadinessRequest<Requirement>),
    Service {
        operation: BuildServiceOperation,
        source_span: source_text::SourceSpan,
        requirement: Requirement,
    },
    Entry(RootBindingRequest),
    Declaration(std::sync::Arc<ProductDeclarationRequest>),
    Exclusion(EnumExclusionRequest),
}

impl<Requirement> Default for BuildSelectionRequest<Requirement> {
    fn default() -> Self {
        Self::Entry(RootBindingRequest::default())
    }
}

impl<Requirement> BuildSelectionRequest<Requirement> {
    pub fn remap_source_spans(
        &mut self,
        mut remap: impl FnMut(source_text::SourceSpan) -> source_text::SourceSpan,
    ) {
        match self {
            Self::ProviderReadiness(request) => {
                request.source_span = remap(request.source_span);
                request.backing.remap_source_spans(remap);
            }
            Self::Service { source_span, .. } => *source_span = remap(*source_span),
            Self::Entry(request) => request.source_span = remap(request.source_span),
            Self::Declaration(request) => {
                std::sync::Arc::make_mut(request).remap_source_spans(remap)
            }
            Self::Exclusion(request) => request.source_span = remap(request.source_span),
        }
    }
    pub fn requires_lexical_subject(&self) -> bool {
        match self {
            Self::Exclusion(_) => true,
            Self::Declaration(request) => matches!(
                request.operation,
                BuildOperation::ProviderSelection
                    | BuildOperation::ProviderExport
                    | BuildOperation::RepresentationSelection
                    | BuildOperation::NativeBinding
                    | BuildOperation::NativeExport
                    | BuildOperation::ServiceExclusion
                    | BuildOperation::BoundaryAcceptance
                    | BuildOperation::ServiceAudit
                    | BuildOperation::WireCompatibilityRequest
                    | BuildOperation::TestGroupRegistration
                    | BuildOperation::MathematicsExport
            ),
            Self::Entry(_) | Self::ProviderReadiness(_) | Self::Service { .. } => false,
        }
    }

    pub fn source_span(&self) -> source_text::SourceSpan {
        match self {
            Self::Service { source_span, .. } => *source_span,
            Self::ProviderReadiness(request) => request.source_span,
            Self::Entry(request) => request.source_span,
            Self::Declaration(request) => request.source_span,
            Self::Exclusion(request) => request.source_span,
        }
    }

    pub fn entry(&self) -> Option<&RootBindingRequest> {
        match self {
            Self::Entry(request) => Some(request),
            Self::Service { .. }
            | Self::ProviderReadiness(_)
            | Self::Declaration(_)
            | Self::Exclusion(_) => None,
        }
    }

    pub fn designated_operands(&self) -> &[ProductDeclarationOperand] {
        match self {
            Self::ProviderReadiness(request) => std::slice::from_ref(&request.backing),
            Self::Declaration(request) => &request.operands,
            Self::Entry(_) | Self::Exclusion(_) | Self::Service { .. } => &[],
        }
    }

    pub fn map_requirement<Next, Error>(
        self,
        map: impl FnOnce(Requirement) -> Result<Next, Error>,
    ) -> Result<BuildSelectionRequest<Next>, Error> {
        Ok(match self {
            Self::ProviderReadiness(request) => {
                BuildSelectionRequest::ProviderReadiness(ProviderReadinessRequest {
                    source_span: request.source_span,
                    requirement: map(request.requirement)?,
                    backing: request.backing,
                })
            }
            Self::Service {
                operation,
                source_span,
                requirement,
            } => BuildSelectionRequest::Service {
                operation,
                source_span,
                requirement: map(requirement)?,
            },
            Self::Entry(request) => BuildSelectionRequest::Entry(request),
            Self::Declaration(request) => BuildSelectionRequest::Declaration(request),
            Self::Exclusion(request) => BuildSelectionRequest::Exclusion(request),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ProviderReadinessRequest<Requirement> {
    pub source_span: source_text::SourceSpan,
    pub requirement: Requirement,
    pub backing: ProductDeclarationOperand,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ExclusionVocabulary {
    CrashCause,
    PhysicalAuthorityClass,
}

impl ExclusionVocabulary {
    pub const fn type_name(self) -> &'static str {
        match self {
            Self::CrashCause => "CrashCause",
            Self::PhysicalAuthorityClass => "PhysicalAuthorityClass",
        }
    }

    pub const fn helper(self) -> &'static str {
        match self {
            Self::CrashCause => "build_exclusion_crash_code",
            Self::PhysicalAuthorityClass => "build_exclusion_physical_code",
        }
    }

    pub const fn cases(self) -> &'static [&'static str] {
        match self {
            Self::CrashCause => &["Trap", "Abort"],
            Self::PhysicalAuthorityClass => {
                &semantic_vocabulary::TerminalAuthorityClass::CASE_NAMES
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct EnumExclusionRequest {
    pub source_span: source_text::SourceSpan,
    pub vocabulary: ExclusionVocabulary,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutedEnumExclusion {
    pub request: EnumExclusionRequest,
    pub code: u64,
    pub selecting_machine: source_text::SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ProductDeclarationRequest {
    pub source_span: source_text::SourceSpan,
    pub operation: super::BuildOperation,
    pub operands: std::sync::Arc<[ProductDeclarationOperand]>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProductDeclarationOperand {
    pub path: Box<str>,
    pub source_span: source_text::SourceSpan,
    pub application: Option<std::sync::Arc<super::product_operands::ProductStaticOperandGraph>>,
}

impl ProductDeclarationOperand {
    fn remap_source_spans(
        &mut self,
        mut remap: impl FnMut(source_text::SourceSpan) -> source_text::SourceSpan,
    ) {
        self.source_span = remap(self.source_span);
        if let Some(graph) = self.application.as_mut() {
            std::sync::Arc::make_mut(graph).remap_source_spans(remap);
        }
    }
}
impl ProductDeclarationRequest {
    pub fn remap_source_spans(
        &mut self,
        mut remap: impl FnMut(source_text::SourceSpan) -> source_text::SourceSpan,
    ) {
        self.source_span = remap(self.source_span);
        if let Some(operands) = std::sync::Arc::get_mut(&mut self.operands) {
            for operand in operands {
                operand.remap_source_spans(&mut remap);
            }
        } else {
            let mut operands: Vec<_> = self.operands.iter().cloned().collect();
            for operand in &mut operands {
                operand.remap_source_spans(&mut remap);
            }
            self.operands = std::sync::Arc::from(operands);
        }
    }
    pub fn validate_shape(&self) -> Result<(), String> {
        if !self
            .operation
            .product_operand_count_valid(self.operands.len())
        {
            return Err("Build product request has the wrong declaration operand count".into());
        }
        if self.source_span.span.start >= self.source_span.span.end {
            return Err("Build product request has no authored occurrence".into());
        }
        // Bitmask over `WireCompatibilityFact as u8` to reject duplicate fact
        // operands in one linear pass without allocating a set.
        let mut seen_facts = 0u8;
        for (position, operand) in self.operands.iter().enumerate() {
            if operand.path.is_empty()
                || operand.source_span.span.start >= operand.source_span.span.end
            {
                return Err("Build product operand has no authored declaration locator".into());
            }
            if self.operation.product_operand_role(position)
                == Some(ProductOperandRole::MathematicalDefinition)
            {
                if operand.application.is_some() {
                    return Err(format!(
                        "mathematical export operand `{}` must name the whole declaration without generic or ordinary application",
                        operand.path
                    ));
                }
                let locator =
                    semantic_vocabulary::SourceLocator::parse(&operand.path).ok_or_else(|| {
                        format!(
                            "mathematical export operand `{}` is not a valid declaration locator",
                            operand.path
                        )
                    })?;
                if locator.member().is_some()
                    || locator.declaration.contains([
                        '(', ')', '<', '>', '[', ']', ',', '.', ' ', '\t', '\n', '\r',
                    ])
                {
                    return Err(format!(
                        "mathematical export operand `{}` must name one unapplied mathematical declaration",
                        operand.path
                    ));
                }
            }
            if self.operation.product_operand_role(position)
                == Some(ProductOperandRole::WireCompatibilityFact)
            {
                let fact =
                    semantic_vocabulary::source_selections::WireCompatibilityFact::from_name(
                        &operand.path,
                    )
                    .ok_or_else(|| format!("unknown wire compatibility fact `{}`", operand.path))?;
                let bit = 1u8 << (fact as u8);
                if (seen_facts & bit) != 0 {
                    return Err(format!(
                        "wire compatibility fact `{}` is requested twice",
                        operand.path
                    ));
                }
                seen_facts |= bit;
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecutedBuildSelection {
    EnableUnsafe(language_core::core_vocabulary::UnsafeAtom),
    Entry(ProductEntryBinding),
    Declaration(ExecutedProductSelection),
    Exclusion(ExecutedEnumExclusion),
    Native(ExecutedNativeBinding),
    NativeExport(ExecutedNativeExport),
}

/// Configuration frozen when the Build that registered the group returns.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestGroupConfiguration {
    pub disabled: bool,
    pub tags: Vec<Box<str>>,
    /// Ordinary provider choices made with this registration's issued handle.
    pub providers: Vec<ExecutedProductSelection>,
    pub inputs: TestInvocationInputs,
    pub expected: TestExpectations,
    pub engines: Vec<TestTargetEngines>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum TestEnginePolicy {
    #[default]
    IfAvailable,
    Required,
    Disabled,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TestEngineSelection {
    pub psi: TestEnginePolicy,
    pub native: TestEnginePolicy,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TestTargetEngines {
    pub target: super::ProductTarget,
    pub selection: TestEngineSelection,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TestInvocationInputs {
    pub private_filesystem: bool,
    pub stdin: Option<std::sync::Arc<[u8]>>,
    /// Sorted by path bytes with unique keys.
    pub files: Vec<(Vec<u8>, std::sync::Arc<[u8]>)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TestExpectations {
    pub stdout: Option<std::sync::Arc<[u8]>>,
    pub stderr: Option<std::sync::Arc<[u8]>>,
    /// Sorted by path bytes with unique keys.
    pub files: Vec<(Vec<u8>, TestFileExpectation)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TestFileExpectation {
    Observe,
    Missing,
    Bytes(std::sync::Arc<[u8]>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutedProductSelection {
    pub test_group: Option<TestGroupConfiguration>,
    pub static_environment:
        Option<std::sync::Arc<super::product_operands::ProductStaticEnvironment>>,
    pub target: Option<super::ProductTarget>,
    pub request: std::sync::Arc<ProductDeclarationRequest>,
    pub selecting_machine: Option<source_text::SourceSpan>,
    pub composition: Option<CompositionMode>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutedNativeBinding {
    pub request: std::sync::Arc<ProductDeclarationRequest>,
    pub target: super::ProductTarget,
    pub locator: semantic_vocabulary::NativeBindingLocator,
    pub selecting_machine: source_text::SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutedNativeExport {
    pub request: std::sync::Arc<ProductDeclarationRequest>,
    pub target: super::ProductTarget,
    pub locator: semantic_vocabulary::ForeignExportCandidate,
    pub selecting_machine: source_text::SourceSpan,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct RootBindingRequest {
    pub source_span: source_text::SourceSpan,
    pub slot: Box<str>,
    pub implementation: RootBindingOperand,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum RootBindingOperand {
    AuthoredPath(Box<str>),
    #[default]
    Description,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DescribedProductEntry {
    pub declaration: source_admission::RetainedDeclaration,
    pub machine_name: Box<str>,
    pub slot: Box<str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DescribedProductSchema {
    pub declaration: source_admission::RetainedDeclaration,
    pub canonical_path: Box<str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DescribedProductProvider {
    pub declaration: source_admission::RetainedDeclaration,
    pub canonical_path: Box<str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RootBindingSelection {
    AuthoredPath(Box<str>),
    Described(DescribedProductEntry),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProductEntryBinding {
    pub source_span: source_text::SourceSpan,
    pub slot: Box<str>,
    pub implementation: RootBindingSelection,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeBindingSource {
    pub producer: NativeBindingProducer,
    pub requirement_path: Box<str>,
    pub source_occurrence_digest: [u8; 32],
    pub resolution_stratum: source_admission::SourceResolutionStratum,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedNativeIntent {
    pub declaration: u32,
    pub target: ProductTarget,
    pub locator: semantic_vocabulary::NativeBindingLocator,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct NativeBindingFormation {
    pub request: std::sync::Arc<ProductDeclarationRequest>,
    pub author: source_text::SourceSpan,
    pub author_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub root_scope: bool,
    pub declaration_path: Box<str>,
    pub callable_identity: Box<str>,
    pub source_occurrence_digest: [u8; 32],
    pub resolution_stratum: source_admission::SourceResolutionStratum,
}
impl NativeBindingFormation {
    pub fn seal(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
    ) -> Result<NativeBindingSource, String> {
        // Fail closed unless the formation was authored in the root Build
        // scope of the sealing package, so one package cannot emit native
        // bindings under another package's scope.
        if self.author_package.is_some_and(|owner| owner != package) || !self.root_scope {
            return Err(
                "native output cannot substitute another checked Build package's scope".into(),
            );
        }
        let [operand] = self.request.operands.as_ref() else {
            return Err("native formation lost its requirement".into());
        };
        Ok(NativeBindingSource {
            producer: NativeBindingProducer {
                package,
                declaration_path: std::sync::Arc::from(self.declaration_path.as_ref()),
                callable_identity: std::sync::Arc::from(self.callable_identity.as_ref()),
            },
            requirement_path: operand.path.clone(),
            source_occurrence_digest: self.source_occurrence_digest,
            resolution_stratum: self.resolution_stratum,
        })
    }
}

#[cfg(test)]
mod native_formation_tests {
    use super::*;
    #[test]
    fn native_output_never_crosses_checked_package_scope() {
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let other = semantic_vocabulary::PackageKeyIdentity::from_digest([8; 32]).unwrap();
        let mut formation = NativeBindingFormation {
            request: std::sync::Arc::new(ProductDeclarationRequest {
                source_span: Default::default(),
                operation: BuildOperation::NativeBinding,
                operands: vec![ProductDeclarationOperand {
                    application: None,
                    path: "Raw::read".into(),
                    source_span: Default::default(),
                }]
                .into(),
            }),
            author: Default::default(),
            author_package: Some(package),
            root_scope: true,
            declaration_path: "build".into(),
            callable_identity: "build(@mutable Build)".into(),
            source_occurrence_digest: [9; 32],
            resolution_stratum: source_admission::SourceResolutionStratum::Base,
        };
        assert_eq!(formation.seal(package).unwrap().producer.package, package);
        formation.root_scope = false;
        assert!(formation.seal(package).is_err());
        formation.root_scope = true;
        assert!(formation.seal(other).is_err());
        formation.author_package = None;
        assert!(formation.seal(package).is_ok());
        formation.root_scope = false;
        assert!(formation.seal(package).is_err());
    }
}
