// Read-only inspection of explicit, closed provider exports. The component
// inventory also covers entry points and internal candidates for composition.
// Neither belongs in a generic tool's list of selectable operations.

use crate::VerifiedComponent;
use std::sync::Arc;
use terminal_codec::{CanonicalTerminalArtifact, CanonicalTerminalArtifactError, PsiLoadLimits};
use terminal_psi::{TerminalModule, TerminalProviderExport};

/// A host can describe a supplier without authorizing its producer. Keep the
/// received artifact private: inspection has no route to an executable handle.
pub struct InspectedComponent {
    artifact: Arc<CanonicalTerminalArtifact>,
}

pub fn inspect_component(
    bytes: &[u8],
    limits: PsiLoadLimits,
) -> Result<InspectedComponent, CanonicalTerminalArtifactError> {
    let artifact = CanonicalTerminalArtifact::from_bytes_within(bytes, limits)?;
    Ok(InspectedComponent {
        artifact: Arc::new(artifact),
    })
}

impl VerifiedComponent {
    /// Reuse the exact artifact already checked against the component description.
    pub fn inspect_component(&self) -> InspectedComponent {
        InspectedComponent {
            artifact: Arc::clone(self.shared_artifact()),
        }
    }
}

impl InspectedComponent {
    pub fn export_count(&self) -> usize {
        self.artifact
            .semantic_module()
            .interfaces
            .provider_exports
            .len()
    }

    pub fn export_at(&self, position: usize) -> Option<ProviderExport<'_>> {
        let module = self.artifact.semantic_module();
        let record = module.interfaces.provider_exports.get(position)?;
        Some(ProviderExport {
            artifact: &self.artifact,
            module,
            record,
            position,
        })
    }

    /// A consumer must match one whole closed requirement. Ambiguous exports
    /// are not resolved by provider order or by a friendly name.
    pub fn unique_export(
        &self,
        declaration: &str,
        application: &str,
    ) -> Option<ProviderExport<'_>> {
        let mut matches = (0..self.export_count()).filter_map(|position| {
            self.export_at(position).filter(|export| {
                export.declaration() == declaration && export.application() == application
            })
        });
        let first = matches.next()?;
        matches.next().is_none().then_some(first)
    }
}

pub struct ProviderExport<'component> {
    artifact: &'component CanonicalTerminalArtifact,
    module: &'component TerminalModule,
    record: &'component TerminalProviderExport,
    position: usize,
}

impl<'component> ProviderExport<'component> {
    /// Index in this artifact's explicit export table, never a machine index.
    pub fn position(&self) -> usize {
        self.position
    }

    pub fn declaration(&self) -> &'component str {
        self.module
            .identities
            .text(self.record.schema_declaration)
            .expect("verified export schema declaration")
    }

    pub fn application(&self) -> &'component str {
        self.module
            .identities
            .text(self.record.schema_application)
            .expect("verified export schema application")
    }

    pub fn provider(&self) -> &'component str {
        self.module
            .identities
            .text(self.record.provider_identity)
            .expect("verified provider identity")
    }

    pub fn provider_declaration(&self) -> &'component str {
        self.module
            .identities
            .text(self.record.provider_declaration)
            .expect("verified provider declaration")
    }
}

use service_surface::{
    ServiceDomainMembership, ServiceMembershipSubject, ServiceMethod, ServiceSurface,
};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, StructuralAccess,
    StructuralTypeShape,
};

/// Scoped to the whole saved artifact, including its optional sections.
/// A display name, a method slot or a machine-width signature alone cannot
/// identify a binding after replacing a supplier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ActionIdentity {
    pub artifact: terminal_codec::TerminalArtifactIdentity,
    pub export_position: usize,
    pub action_position: usize,
    pub declared_type_signature: [u8; 32],
}

/// Current Psi carries contracts but no retained reflection graphs. Never
/// enumerate storage fields to simulate an opt-in public schema.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SchemaAvailability {
    Unavailable(SchemaUnavailable),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SchemaUnavailable {
    NotRetained,
}

pub struct ActionValue<'component> {
    pub type_identity: &'component str,
    pub access: StructuralAccess,
    pub schema: SchemaAvailability,
    parameter: Option<usize>,
    domains: &'component [ServiceDomainMembership],
}

impl ActionValue<'_> {
    /// Keep entry requirements and normal-return guarantees distinct.
    pub fn memberships(&self) -> impl Iterator<Item = &ServiceDomainMembership> {
        self.domains
            .iter()
            .filter(|membership| match membership.subject {
                ServiceMembershipSubject::Input(position)
                | ServiceMembershipSubject::NormalInput(position) => {
                    self.parameter == Some(position as usize)
                }
                ServiceMembershipSubject::NormalResult => self.parameter.is_none(),
            })
    }
}

pub struct ActionEffects<'component> {
    pub reaches: &'component [Box<str>],
    pub may_block: bool,
    pub may_suspend: bool,
    pub crashes: &'component [terminal_psi::CrashRouteBucket],
    pub terminates: bool,
    pub termination_premises: &'component [service_surface::ServiceProgressPremise],
}

pub struct ExportAction<'component> {
    pub identity: ActionIdentity,
    pub name: &'component str,
    pub requirement: &'component str,
    method: &'component ServiceMethod,
    boundary: &'component BoundaryMachineDeclaration,
    parameters: Vec<ActionValue<'component>>,
    result: Option<ActionValue<'component>>,
}

impl<'component> ExportAction<'component> {
    pub fn parameter_count(&self) -> usize {
        self.parameters.len()
    }

    pub fn parameter_at(&self, position: usize) -> Option<&ActionValue<'component>> {
        self.parameters.get(position)
    }

    pub fn result_of(&self) -> Option<&ActionValue<'component>> {
        self.result.as_ref()
    }

    pub fn effects_of(&self) -> ActionEffects<'component> {
        ActionEffects {
            reaches: &self.method.service_reach,
            may_block: self.method.may_block,
            may_suspend: self.method.may_suspend,
            crashes: &self.boundary.crash_routes,
            terminates: self.method.terminates_guarantee,
            termination_premises: &self.method.termination_premises,
        }
    }
}

pub struct ExportActions<'component>(Vec<ExportAction<'component>>);

impl<'component> ExportActions<'component> {
    pub fn action_count(&self) -> usize {
        self.0.len()
    }

    pub fn action_at(&self, position: usize) -> Option<&ExportAction<'component>> {
        self.0.get(position)
    }
}

impl<'component> ProviderExport<'component> {
    /// Match the checked member record by exact requirement, then present
    /// methods in service order, independent of boundary table numbering.
    pub fn actions(&self) -> Result<ExportActions<'component>, String> {
        let schema = self.module.service_schema(
            self.record.schema_declaration,
            self.record.schema_application,
        )?;
        let surface = schema.surface.as_ref();
        let mut boundaries = std::collections::BTreeMap::new();
        self.record
            .check_member_contracts(self.module, |boundary, method| {
                if boundaries
                    .insert(method.requirement_identity, boundary)
                    .is_some()
                {
                    return Err("duplicate exported requirement");
                }
                Ok(())
            })?;
        let artifact = self.artifact.manifest().identity();
        let mut actions = Vec::with_capacity(surface.methods.len());
        for (action_position, method) in surface.methods.iter().enumerate() {
            let boundary = boundaries
                .get(&method.requirement_identity)
                .and_then(|identity| self.module.boundary_machine(*identity))
                .ok_or("missing exported boundary")?;
            let identity = ActionIdentity {
                artifact,
                export_position: self.position,
                action_position,
                declared_type_signature: method.declared_type_signature,
            };
            actions.push(describe_action(
                self.module,
                identity,
                surface,
                method,
                boundary,
            )?);
        }
        Ok(ExportActions(actions))
    }
}

fn describe_action<'component>(
    module: &'component TerminalModule,
    identity: ActionIdentity,
    surface: &'component ServiceSurface,
    method: &'component ServiceMethod,
    boundary: &'component BoundaryMachineDeclaration,
) -> Result<ExportAction<'component>, &'static str> {
    if !boundary.has_valid_parameter_order()
        || method.parameter_count != boundary.parameter_order.len()
    {
        return Err("exported boundary parameter order differs from its method");
    }
    let describe = |type_identity, access, parameter| ActionValue {
        type_identity: surface.identity_text(type_identity),
        access,
        schema: SchemaAvailability::Unavailable(SchemaUnavailable::NotRetained),
        parameter,
        domains: &method.domain_memberships,
    };
    let mut structural = boundary.structural_parameters.iter();
    let mut parameters = Vec::with_capacity(method.parameter_count);
    for (position, kind) in boundary.parameter_order.iter().enumerate() {
        let access = match kind {
            BoundaryParameterKind::Scalar => StructuralAccess::Owned,
            BoundaryParameterKind::Structural => {
                structural
                    .next()
                    .ok_or("missing exported parameter")?
                    .access
            }
        };
        parameters.push(describe(
            method.parameter_type_identities[position],
            access,
            Some(position),
        ));
    }
    let result = match &boundary.result {
        BoundaryMachineResult::Unit => None,
        BoundaryMachineResult::Scalar(_) => Some(describe(
            method.result_type_identity,
            StructuralAccess::Owned,
            None,
        )),
        BoundaryMachineResult::Structural(result) => {
            let declaration = module
                .structural_type(result.structural_type)
                .ok_or("missing exported result type")?;
            let access = match &declaration.shape {
                StructuralTypeShape::Reference { access, .. } => *access,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. },
                )
                | StructuralTypeShape::ElementView { access, .. } => {
                    access.ok_or("unknown exported view access")?
                }
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { .. },
                ) => StructuralAccess::Owned,
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_) => StructuralAccess::Owned,
                StructuralTypeShape::TypeParameter => return Err("exported result is not closed"),
            };
            Some(describe(method.result_type_identity, access, None))
        }
    };
    if method.has_result != result.is_some() {
        return Err("exported result differs from its method");
    }
    Ok(ExportAction {
        identity,
        name: &method.name,
        requirement: surface.identity_text(method.requirement_identity),
        method,
        boundary,
        parameters,
        result,
    })
}
