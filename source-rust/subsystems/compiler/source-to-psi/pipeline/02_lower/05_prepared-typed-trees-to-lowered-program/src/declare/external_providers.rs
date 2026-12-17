//! Native supply keeps a declaration header, not an invented executable body.
//! Candidates are unsealed questions until the lowered checker proves them.

use arena::IdTable;
use semantic_vocabulary::ExternalBindingIdentity;
use semantic_vocabulary::{BoundaryMachineId, MachineId, PackageKeyIdentity};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;
use terminal_psi::{ExternalProviderConformance, ExternalProviderOwner, TerminalModule};

use crate::{Signature, callables::CallableNamespace, declare::boundaries::BoundaryNamespace};

pub use terminal_check_tables::contracts::ExternalProviderCandidate;

#[derive(Debug, Clone)]
pub(crate) struct ProviderOwnerSource {
    pub nominal: SymbolHandle,
    pub identity: String,
    pub package: Option<PackageKeyIdentity>,
}
#[derive(Debug, Clone)]
pub(crate) struct ExternalProviderSource {
    pub source: SymbolHandle,
    pub satisfaction: arena::Handle<crate::source_state::machine::TraitConformance>,
    pub state: SymbolHandle,
    pub requirement: BoundaryMachineId,
    pub signature: Signature,
    pub envelope: crate::publication::reach::SourceEnvelope,
    pub declaration: crate::declare::BoundaryDeclarationSource,
    pub provider: Option<ProviderOwnerSource>,
    pub package: Option<PackageKeyIdentity>,
    pub requirement_package: Option<PackageKeyIdentity>,
    pub target: Option<String>,
    pub binding: ExternalBindingIdentity,
    pub sealed_intrinsic: Option<terminal_psi::TerminalSealedNativeIntrinsic>,
    pub boundary: Option<BoundaryMachineId>,
    pub completion: semantic_vocabulary::BoundaryCompletion,
}
#[derive(Debug, Clone, Default)]
pub(crate) struct ExternalProviderNamespace {
    pub rows: Vec<ExternalProviderSource>,
    pub selected: Vec<SymbolHandle>,
    pub prepared: bool,
}
impl ExternalProviderNamespace {
    pub(crate) fn publish(
        &self,
        context: MachineId,
        signatures: &IdTable<MachineId, Signature>,
        outcomes: &IdTable<MachineId, crate::Outcome>,
        records: &crate::lower::places::Records<'_>,
        callables: &CallableNamespace,
        boundaries: &BoundaryNamespace,
        services: &crate::publication::reach::ServiceMap,
        qualifications: &mut crate::qualifications::Qualifications,
        module: &mut TerminalModule,
        typed_source: Option<&crate::source_state::TypedTrees>,
    ) -> Checked<Vec<ExternalProviderCandidate>> {
        let foreign = |detail| crate::publication::identity(context, detail);
        if !module.interfaces.external_providers.is_empty() {
            return Err(foreign(
                "native candidates cannot overwrite checked provider publication",
            ));
        }
        if self.rows.is_empty() {
            return Ok(Vec::new());
        }
        qualifications.identities = std::mem::take(&mut module.identities).into_builder();
        let mut toolchain_sources = None;
        let mut candidates = Vec::with_capacity(self.rows.len());
        for source in &self.rows {
            let required = boundaries
                .row(source.requirement)
                .ok_or_else(|| foreign("native candidate lost its exact boundary requirement"))?;
            let boundary = module
                .boundary_machine(source.requirement)
                .ok_or_else(|| foreign("native candidate requirement has no published header"))?;
            let checked_requirement = boundary.declaration.as_ref().ok_or_else(|| {
                foreign("native candidate requirement lost its source declaration")
            })?;
            let mut header = |signature: &Signature| {
                crate::lower::signature_header(
                    context,
                    signature,
                    signatures,
                    outcomes,
                    records,
                    callables,
                    boundaries,
                    qualifications,
                )
            };
            let supplied = header(&source.signature)?;
            let required_header = header(&required.signature)?;
            let required_envelope = services.envelope(context, &required.envelope)?;
            let supplied_envelope = services.envelope(context, &source.envelope)?;
            let realization = crate::declare::provider_declaration(
                typed_source,
                &qualifications.domain_sources,
                &source.declaration,
                &source.signature,
                &supplied.proof,
                &supplied_envelope,
                services,
                &module.types.structural_types,
                &mut qualifications.identities,
            )
            .map_err(foreign)?;
            let provider = source
                .provider
                .as_ref()
                .map(|owner| -> Checked<ExternalProviderOwner> {
                    let typed = typed_source.ok_or_else(|| {
                        foreign("native provider owner lost its immutable source declaration table")
                    })?;
                    let sources = match toolchain_sources {
                        Some(sources) => sources,
                        None => {
                            let resolved =
                                typed.symbols.toolchain_source_identities().map_err(|_| {
                                    foreign(
                                        "native provider owner lost its exact toolchain source identities",
                                    )
                                })?;
                            toolchain_sources = Some(resolved);
                            resolved
                        }
                    };
                    let declaration = crate::declare::nominal(
                        typed,
                        sources,
                        owner.nominal,
                        &mut qualifications.identities,
                    )
                    .map_err(foreign)?;
                    Ok(ExternalProviderOwner {
                        declaration: terminal_psi::NominalDeclarationIdentity::new(declaration),
                        identity: qualifications.identities.intern(&owner.identity),
                        package: owner.package,
                    })
                })
                .transpose()?;
            candidates.push(ExternalProviderCandidate {
                source: source.source,
                state: source.state,
                requirement: source.requirement,
                required: required_header,
                supplied,
                required_envelope,
                supplied_envelope,
                completion: source.completion,
                native_boundary: source.boundary,
                conformance: ExternalProviderConformance {
                    requirement: checked_requirement.source.machine.clone(),
                    requirement_identity: boundary.identity,
                    requirement_package: source.requirement_package,
                    numeric_intrinsic: boundary.numeric_intrinsic,
                    requirement_schema: None,
                    target: source.target.clone(),
                    realization,
                    realization_package: source.package,
                    provider,
                    binding: source.binding.clone(),
                    sealed_intrinsic: source.sealed_intrinsic,
                },
            });
        }
        module.identities = std::mem::take(&mut qualifications.identities).build();
        Ok(candidates)
    }
}
