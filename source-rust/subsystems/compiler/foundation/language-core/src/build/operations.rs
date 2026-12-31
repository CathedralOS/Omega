// We define the closed catalog of authored Build operations (`BuildOperation`),
// the Product declaration roles each operand position selects
// (`ProductOperandRole`), and the prelude facets/methods (`BuildFacet`,
// `BuildFacetMethod`) authenticated on Build receivers. Keeping authored
// spellings, operand counts, roles, and recording-protocol pairs in one table
// ensures source typing, preparation, and validation agree on every Build call.

// Scope boundary: this module owns only the operation/facet vocabulary and
// static shape predicates. Call lowering, protocol emission, and host execution
// live in source typing and the Build host.

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BuildOperation {
    ProviderReadiness,
    ProviderSelection,
    RepresentationSelection,
    ServiceExclusion,
    ServiceAudit,
    OptimizationSelection,
    OptimizationReportRequest,
    BoundaryAcceptance,
    WireCompatibilityRequest,
    LogWriteLine,
    NativeBinding,
    /// Export a Product function or immutable `CLayout`/`LayoutStorage` data declaration
    /// under a typed foreign shared-library locator (`Build::export_native`).
    NativeExport,
    // `builder.tests.group<Requirement>()` (wiki/spec/build/testing.md): one
    // exact trait machine requirement registered as a test group.
    TestGroupRegistration,
    ParameterDescription,
    FieldDescription,
    CaseDescription,
    ServiceDescription,
    EnableUnsafe,
    /// Make a closed satisfaction available to consumers of this Product.
    ProviderExport,
    /// Publish one public, transparent mathematical `let` definition in Psi (`Build::export_mathematics`).
    MathematicsExport,
}

impl BuildOperation {
    pub const fn uses_tests_facet(self) -> bool {
        matches!(self, Self::TestGroupRegistration)
    }
    pub const fn has_designated_operands(self) -> bool {
        self.selects_product_declarations()
            || matches!(
                self,
                Self::ProviderReadiness | Self::ServiceDescription | Self::EnableUnsafe
            )
    }
    pub const fn selects_product_declarations(self) -> bool {
        matches!(
            self,
            Self::ProviderSelection
                | Self::ProviderExport
                | Self::NativeBinding
                | Self::NativeExport
                | Self::ServiceExclusion
                | Self::ServiceAudit
                | Self::BoundaryAcceptance
                | Self::WireCompatibilityRequest
                | Self::RepresentationSelection
                | Self::TestGroupRegistration
                | Self::MathematicsExport
        )
    }

    // @Note: excludes `ParameterDescription`, `FieldDescription`, and
    // `CaseDescription`, which are reached via `reflect::*` spellings rather
    // than bare Build call targets (matching `from_call_target`).
    pub const ALL: [Self; 17] = [
        Self::ProviderReadiness,
        Self::ServiceDescription,
        Self::EnableUnsafe,
        Self::ProviderSelection,
        Self::ProviderExport,
        Self::RepresentationSelection,
        Self::ServiceExclusion,
        Self::ServiceAudit,
        Self::OptimizationSelection,
        Self::OptimizationReportRequest,
        Self::BoundaryAcceptance,
        Self::WireCompatibilityRequest,
        Self::LogWriteLine,
        Self::NativeBinding,
        Self::NativeExport,
        Self::TestGroupRegistration,
        Self::MathematicsExport,
    ];

    pub const fn authored_spelling(self) -> &'static str {
        match self {
            Self::ServiceDescription => "service",
            Self::EnableUnsafe => "enable_unsafe",
            Self::ParameterDescription => "reflect::parameter",
            Self::FieldDescription => "reflect::field",
            Self::CaseDescription => "reflect::case_of",
            Self::NativeBinding => "bind_native",
            Self::NativeExport => "export_native",
            Self::ProviderReadiness => "await_provider",
            Self::ProviderSelection => "select_provider",
            Self::ProviderExport => "export_provider",
            Self::RepresentationSelection => "select_representation",
            Self::ServiceExclusion => "exclude_service",
            Self::ServiceAudit => "audit_service",
            Self::OptimizationSelection => "enable",
            Self::OptimizationReportRequest => "emit_report",
            Self::BoundaryAcceptance => "accept_boundary",
            Self::WireCompatibilityRequest => "require_wire_compatibility",
            Self::LogWriteLine => "write_line",
            Self::TestGroupRegistration => "group",
            Self::MathematicsExport => "export_mathematics",
        }
    }

    pub fn from_call_target(target: &str) -> Option<Self> {
        Some(match target {
            "await_provider" => Self::ProviderReadiness,
            "service" => Self::ServiceDescription,
            "enable_unsafe" => Self::EnableUnsafe,
            "select_provider" => Self::ProviderSelection,
            "export_provider" => Self::ProviderExport,
            "select_representation" => Self::RepresentationSelection,
            "exclude_service" => Self::ServiceExclusion,
            "audit_service" => Self::ServiceAudit,
            "enable" => Self::OptimizationSelection,
            "emit_report" => Self::OptimizationReportRequest,
            "accept_boundary" => Self::BoundaryAcceptance,
            "require_wire_compatibility" => Self::WireCompatibilityRequest,
            "write_line" => Self::LogWriteLine,
            "bind_native" => Self::NativeBinding,
            "export_native" => Self::NativeExport,
            "group" => Self::TestGroupRegistration,
            "export_mathematics" => Self::MathematicsExport,
            _ => return None,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ProductOperandRole {
    BoundarySubject,
    RootGrantSubject,
    Provider,
    Requirement,
    // An ordinary (non-boundary) trait machine requirement: the exact
    // identity a test group registers (wiki/spec/build/testing.md).
    TestRequirement,
    Data,
    Representation,
    WireCompatibilityFact,
    Formal,
    Field,
    Case,
    /// A domain naming a qualification inside a static Product type argument.
    Domain,
    CheckedMachine,
    /// A public, transparent mathematical `let` declaration (`Build::export_mathematics`).
    MathematicalDefinition,
}

impl BuildOperation {
    pub const fn product_operand_role(self, position: usize) -> Option<ProductOperandRole> {
        use ProductOperandRole as Role;
        match (self, position) {
            (
                Self::ProviderSelection
                | Self::ProviderExport
                | Self::ProviderReadiness
                | Self::ServiceExclusion
                | Self::ServiceAudit
                | Self::ServiceDescription,
                0,
            ) => Some(Role::BoundarySubject),
            (Self::ProviderSelection | Self::ProviderExport | Self::ProviderReadiness, 1) => {
                Some(Role::Provider)
            }
            (Self::BoundaryAcceptance, 0) => Some(Role::RootGrantSubject),
            (Self::ParameterDescription, 0) => Some(Role::Formal),
            (Self::FieldDescription, 0) => Some(Role::Field),
            (Self::CaseDescription, 0) => Some(Role::Case),
            (Self::NativeBinding | Self::NativeExport, 0) => Some(Role::Requirement),
            (Self::TestGroupRegistration, 0) => Some(Role::TestRequirement),
            (Self::TestGroupRegistration, 1) => Some(Role::CheckedMachine),
            (Self::RepresentationSelection, 0) | (Self::WireCompatibilityRequest, 0..=3) => {
                Some(Role::Data)
            }
            (Self::RepresentationSelection, 1) => Some(Role::Representation),
            (Self::WireCompatibilityRequest, 4..) => Some(Role::WireCompatibilityFact),
            (Self::MathematicsExport, 0) => Some(Role::MathematicalDefinition),
            _ => None,
        }
    }

    pub const fn product_operand_count_valid(self, count: usize) -> bool {
        match self {
            Self::ServiceDescription
            | Self::EnableUnsafe
            | Self::NativeBinding
            | Self::NativeExport
            | Self::ParameterDescription
            | Self::FieldDescription
            | Self::CaseDescription => count == 1,
            Self::ProviderSelection
            | Self::ProviderExport
            | Self::ProviderReadiness
            | Self::RepresentationSelection => count == 2,
            Self::ServiceExclusion
            | Self::ServiceAudit
            | Self::BoundaryAcceptance
            | Self::MathematicsExport => count == 1,
            Self::TestGroupRegistration => matches!(count, 1 | 2),
            Self::WireCompatibilityRequest => count >= 5,
            Self::OptimizationSelection | Self::OptimizationReportRequest | Self::LogWriteLine => {
                false
            }
        }
    }

    // The checked recording call must agree with the authored request.
    // Keep its ordinary operands beside its name so preparation and
    // validation cannot admit a different Product operation's protocol.
    pub const fn product_recording_operation(
        self,
    ) -> Option<(crate::build_protocol::SelectionProtocolOperation, usize)> {
        use crate::build_protocol::SelectionProtocolOperation as Protocol;
        match self {
            Self::TestGroupRegistration => Some((Protocol::RegisterTestGroup, 1)),
            Self::NativeBinding => Some((Protocol::BindNative, 3)),
            Self::NativeExport => Some((Protocol::ExportNative, 3)),
            Self::ParameterDescription => Some((Protocol::DescribeParameter, 0)),
            Self::FieldDescription => Some((Protocol::DescribeField, 0)),
            Self::CaseDescription => Some((Protocol::DescribeCase, 0)),
            Self::ProviderSelection => Some((Protocol::SelectProvider, 3)),
            Self::ProviderReadiness => Some((Protocol::AwaitProvider, 1)),
            Self::ProviderExport
            | Self::ServiceExclusion
            | Self::ServiceAudit
            | Self::BoundaryAcceptance
            | Self::WireCompatibilityRequest
            | Self::RepresentationSelection
            | Self::MathematicsExport => Some((Protocol::Select, 1)),
            Self::OptimizationSelection
            | Self::OptimizationReportRequest
            | Self::LogWriteLine
            | Self::ServiceDescription
            | Self::EnableUnsafe => None,
        }
    }
}
/// Data declarations owned by the installed Build prelude.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BuildFacet {
    BuildTests,
    BuildDeclarations,
    ProductEntryRef,
    ProductTypeSchema,
    ProductProviderRef,
    RequiredOutput,
    TestGroupSettings,
    BuildLog,
    Optimizations,
}

/// A method selected on an authenticated Build receiver.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BuildFacetMethod {
    Group,
    Entry,
    Schema,
    Provider,
    ProductTypeSchemaPath,
    ProductProviderRefPath,
    RequiredOutputPath,
    Engine,
    Tag,
    Stdin,
    Stdout,
    Stderr,
    File,
    Directory,
    PrivateFilesystem,
    WriteLine,
    Enable,
    Disable,
    DisableAll,
    EmitReport,
}

impl BuildFacet {
    pub fn installed(name: &str) -> Option<Self> {
        Some(match name {
            "BuildTests" => Self::BuildTests,
            "BuildDeclarations" => Self::BuildDeclarations,
            "ProductEntryRef" => Self::ProductEntryRef,
            "ProductTypeSchema" => Self::ProductTypeSchema,
            "ProductProviderRef" => Self::ProductProviderRef,
            "RequiredOutput" => Self::RequiredOutput,
            "TestGroupSettings" => Self::TestGroupSettings,
            "BuildLog" => Self::BuildLog,
            "Optimizations" => Self::Optimizations,
            _ => return None,
        })
    }

    pub fn method(self, member: &str) -> Option<BuildFacetMethod> {
        Some(match (self, member) {
            (Self::BuildTests, "group") => BuildFacetMethod::Group,
            (Self::BuildDeclarations, "entry") => BuildFacetMethod::Entry,
            (Self::BuildDeclarations, "schema") => BuildFacetMethod::Schema,
            (Self::BuildDeclarations, "provider") => BuildFacetMethod::Provider,
            (Self::ProductTypeSchema, "path") => BuildFacetMethod::ProductTypeSchemaPath,
            (Self::ProductProviderRef, "path") => BuildFacetMethod::ProductProviderRefPath,
            (Self::RequiredOutput, "path") => BuildFacetMethod::RequiredOutputPath,
            (Self::TestGroupSettings, "engine") => BuildFacetMethod::Engine,
            (Self::TestGroupSettings, "tag") => BuildFacetMethod::Tag,
            (Self::TestGroupSettings, "stdin") => BuildFacetMethod::Stdin,
            (Self::TestGroupSettings, "stdout") => BuildFacetMethod::Stdout,
            (Self::TestGroupSettings, "stderr") => BuildFacetMethod::Stderr,
            (Self::TestGroupSettings, "file") => BuildFacetMethod::File,
            (Self::TestGroupSettings, "directory") => BuildFacetMethod::Directory,
            (Self::TestGroupSettings, "private_filesystem") => BuildFacetMethod::PrivateFilesystem,
            (Self::BuildLog, "write_line") => BuildFacetMethod::WriteLine,
            (Self::Optimizations, "enable") => BuildFacetMethod::Enable,
            (Self::Optimizations, "disable") => BuildFacetMethod::Disable,
            (Self::Optimizations, "disable_all") => BuildFacetMethod::DisableAll,
            (Self::Optimizations, "emit_report") => BuildFacetMethod::EmitReport,
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{BuildOperation, ProductOperandRole};
    use crate::build_protocol::SelectionProtocolOperation;

    #[test]
    fn mathematics_export_operation_contract() {
        let operation = BuildOperation::MathematicsExport;
        assert_eq!(operation.authored_spelling(), "export_mathematics");
        assert_eq!(
            BuildOperation::from_call_target("export_mathematics"),
            Some(operation)
        );
        assert!(operation.selects_product_declarations());
        assert!(operation.has_designated_operands());
        assert!(!operation.uses_tests_facet());
        assert_eq!(
            operation.product_operand_role(0),
            Some(ProductOperandRole::MathematicalDefinition)
        );
        assert_eq!(operation.product_operand_role(1), None);
        assert!(!operation.product_operand_count_valid(0));
        assert!(operation.product_operand_count_valid(1));
        assert!(!operation.product_operand_count_valid(2));
        assert_eq!(
            operation.product_recording_operation(),
            Some((SelectionProtocolOperation::Select, 1))
        );
    }
}
