// Complete, inert comparison rows (`PackagePolicyRow` and
// `PackagePolicyRowKind`) used to diff package policies and drive `omega.lock`
// acceptance and audit prompts.
//
// `PACKAGE_POLICY_ROW_VERSION` pins the single active comparison row schema
// version. `PackagePolicyRowKind::tag_and_name` pairs each variant with its
// persisted byte tag and authored text spelling in one table so wire and text
// representations cannot drift. Resource ceilings and usage counters live in
// `limits`.

use crate::record::accessors::field_projection_accessors;
mod limits;
pub use limits::{PackagePolicyRowLimits, PackagePolicyRowUsage};

pub const PACKAGE_POLICY_ROW_VERSION: u16 = crate::encoding::PACKAGE_POLICY_BASELINE_VERSION;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyRowKind {
    Header,
    PublicTrait,
    PublicConformance,
    PublicDomain,
    PublicProposition,
    PublicConst,
    PublicOperator,
    PublicData,
    Callable,
    SelectedProviderAssociation,
    TerminalService,
    TerminalPermission,
    RepresentationTarget,
    RepresentationDeclaration,
    RepresentationAvailability,
    RepresentationSelection,
    RepresentationDemand,
    ExternalSupply,
    DangerousCapability,
    DangerousSlack,
    SemanticDependency,
    SymbolicBoundaryDemand,
    RestrictedBuildRequest,
    ServiceAudit,
    NativeBinding,
    ComponentAssumption,
    PublicTypeAlias,
    PublicMathematicalDefinition,
    DomainIssuance,
}

impl PackagePolicyRowKind {
    /// The runtime decisions retained for a locked root Product occurrence.
    pub const fn requires_runtime_consent(self) -> bool {
        matches!(self, Self::TerminalPermission | Self::ComponentAssumption)
    }

    /// Whether a row is retained in `omega.lock` acceptance rows.
    /// `DomainIssuance` records restricted domains so a later change to
    /// unrestricted issuance is highlighted without turning restricted domains
    /// into blocking consent prompts.
    pub const fn retained_in_acceptance(self, initial: bool) -> bool {
        initial || matches!(self, Self::DomainIssuance)
    }

    // @Volatile: byte tags are persisted in policy row wire encodings and
    // `omega.lock` baselines; never renumber existing variants.
    pub const fn tag_and_name(self) -> (u8, &'static str) {
        match self {
            Self::Header => (0, "header"),
            Self::PublicTrait => (1, "public_trait"),
            Self::PublicConformance => (2, "public_conformance"),
            Self::PublicDomain => (3, "public_domain"),
            Self::PublicProposition => (4, "public_proposition"),
            Self::PublicConst => (5, "public_const"),
            Self::PublicOperator => (6, "public_operator"),
            Self::PublicData => (7, "public_data"),
            Self::Callable => (8, "callable"),
            Self::SelectedProviderAssociation => (9, "selected_provider_association"),
            Self::TerminalService => (10, "terminal_service"),
            Self::TerminalPermission => (11, "terminal_permission"),
            Self::RepresentationTarget => (12, "representation_target"),
            Self::RepresentationDeclaration => (13, "representation_declaration"),
            Self::RepresentationAvailability => (14, "representation_availability"),
            Self::RepresentationSelection => (15, "representation_selection"),
            Self::RepresentationDemand => (16, "representation_demand"),
            Self::ExternalSupply => (17, "external_supply"),
            Self::DangerousCapability => (18, "dangerous_capability"),
            Self::DangerousSlack => (19, "dangerous_slack"),
            Self::SemanticDependency => (20, "semantic_dependency"),
            Self::SymbolicBoundaryDemand => (21, "symbolic_boundary_demand"),
            Self::RestrictedBuildRequest => (22, "restricted_build_request"),
            Self::ServiceAudit => (23, "service_audit"),
            Self::NativeBinding => (24, "native_binding"),
            Self::ComponentAssumption => (25, "component_assumption"),
            Self::PublicTypeAlias => (26, "public_type_alias"),
            Self::DomainIssuance => (27, "domain_issuance"),
            Self::PublicMathematicalDefinition => (28, "public_mathematical_definition"),
        }
    }

    pub const fn canonical_tag(self) -> u8 {
        self.tag_and_name().0
    }

    pub const fn as_str(self) -> &'static str {
        self.tag_and_name().1
    }

    pub const fn audit_recommended_on_change(self) -> bool {
        match self {
            Self::RepresentationDeclaration
            | Self::RepresentationAvailability
            | Self::RepresentationSelection
            | Self::RepresentationDemand
            | Self::DangerousSlack
            | Self::ExternalSupply
            | Self::DangerousCapability
            | Self::RestrictedBuildRequest
            | Self::ServiceAudit
            | Self::NativeBinding
            | Self::ComponentAssumption
            | Self::DomainIssuance => true,
            Self::Header
            | Self::RepresentationTarget
            | Self::PublicTrait
            | Self::PublicConformance
            | Self::PublicDomain
            | Self::PublicProposition
            | Self::PublicConst
            | Self::PublicOperator
            | Self::PublicData
            | Self::PublicTypeAlias
            | Self::PublicMathematicalDefinition
            | Self::Callable
            | Self::SelectedProviderAssociation
            | Self::TerminalService
            | Self::TerminalPermission
            | Self::SemanticDependency
            | Self::SymbolicBoundaryDemand => false,
        }
    }

    pub(crate) const fn row_change_audit(self, initial: bool, present: bool) -> bool {
        present || self.audit_recommended_on_change() || (matches!(self, Self::Callable) && initial)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyRow {
    pub(crate) kind: PackagePolicyRowKind,
    pub(crate) key_bytes: Vec<u8>, // Unique sort key within a policy row set.
    pub(crate) canonical_bytes: Vec<u8>, // Binary payload hashed and diffed across revisions.
    pub(crate) canonical_text: String, // Human-readable canonical rendering for review diffs.
    pub(crate) initial_requires_decision: bool,
    pub(crate) audit_recommended_when_present: bool,
}

impl PackagePolicyRow {
    field_projection_accessors!(copied kind: PackagePolicyRowKind);
    field_projection_accessors!(sliced key_bytes: &[u8], canonical_bytes: &[u8]);
    pub fn canonical_text(&self) -> &str {
        &self.canonical_text
    }
    pub fn into_canonical_text(self) -> String {
        self.canonical_text
    }
    field_projection_accessors!(copied initial_requires_decision: bool);
    pub const fn update_requires_decision(&self) -> bool {
        self.initial_requires_decision
    }
    field_projection_accessors!(copied audit_recommended_when_present: bool);
    pub const fn audit_recommended_on_change(&self) -> bool {
        self.kind.row_change_audit(
            self.initial_requires_decision,
            self.audit_recommended_when_present,
        )
    }
}
