// Attaches nominal application roots and callback/adapter composition roots to
// a `TerminalExecutionView`, and prepares an optional entry receipt request.
use crate::{CanonicalTerminalArtifact, CanonicalTerminalArtifactError, TerminalExecutionView};
use diagnostics::Diagnostic;
use psi_publication_records::{CheckedProgramEntryTerminalReceipt, TerminalMachineProvenance};
use terminal_psi::PreparedNominalRoot;

fn entry_diagnostics(error: super::ProgramEntryTerminalReceiptError) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!(
            "terminal-artifact production failed: EntryReceipt({error:?})"
        ))
        .with_refusal_kind(diagnostics::PsiRefusalKind::ArtifactCodecInvalid),
    ]
}

#[derive(Debug, PartialEq, Eq, record_storage::Record)]
pub struct TerminalAdmissionRoot {
    pub machine: semantic_vocabulary::MachineId,
    pub provenance: TerminalMachineProvenance,
}

#[derive(Clone, Copy, Default)]
pub struct TerminalCompositionRoots<'a> {
    pub callbacks: Option<&'a terminal_psi::PreparedTerminalRoots>,
    pub physical_adapter: Option<&'a PreparedNominalRoot>,
}

/// The request retains the declaration and artifact checked during attachment.
/// The source publisher may measure this operation independently of root projection.
pub struct ProgramEntryReceiptRequest<'a> {
    entry: &'a PreparedNominalRoot,
    identity: [u8; 32],
    artifact: Result<&'a CanonicalTerminalArtifact, CanonicalTerminalArtifactError>,
}

impl ProgramEntryReceiptRequest<'_> {
    pub fn check(self) -> Result<CheckedProgramEntryTerminalReceipt, Vec<Diagnostic>> {
        let artifact = self.artifact.map_err(|error| {
            vec![
                Diagnostic::error(error.to_string())
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ArtifactCodecInvalid),
            ]
        })?;
        super::prepare_program_entry_receipt(self.entry, self.identity, artifact)
            .map_err(entry_diagnostics)
    }
}

pub struct AttachedApplicationRoots<'a> {
    pub roots: Vec<Result<TerminalAdmissionRoot, Vec<Diagnostic>>>,
    pub entry_receipt: Option<ProgramEntryReceiptRequest<'a>>,
}

pub struct TerminalApplicationCustody<'a> {
    entry: Option<Result<PreparedNominalRoot, Vec<Diagnostic>>>,
    entry_identity: Option<[u8; 32]>,
    composition: Option<TerminalCompositionRoots<'a>>,
}

impl<'a> TerminalApplicationCustody<'a> {
    // Drop the entry result when neither a receipt nor composition roots are
    // requested so unused entry-resolution diagnostics are never surfaced.
    pub fn prepare(
        entry: Result<PreparedNominalRoot, Vec<Diagnostic>>,
        entry_identity: Option<[u8; 32]>,
        composition: Option<TerminalCompositionRoots<'a>>,
    ) -> Self {
        if entry_identity.is_none() && composition.is_none() {
            return Self {
                entry: None,
                entry_identity,
                composition: None,
            };
        }
        Self {
            entry: Some(entry),
            entry_identity,
            composition,
        }
    }

    pub fn attach<'artifact>(
        &'artifact self,
        view: TerminalExecutionView<'_>,
        artifact: Result<&'artifact CanonicalTerminalArtifact, CanonicalTerminalArtifactError>,
        provenance: &TerminalMachineProvenance,
    ) -> Result<AttachedApplicationRoots<'artifact>, Vec<Diagnostic>> {
        let Some(entry) = &self.entry else {
            return Ok(AttachedApplicationRoots {
                entry_receipt: None,
                roots: Vec::new(),
            });
        };
        let entry = entry.as_ref().map_err(Clone::clone)?;
        // Refuse mixing an execution view and portable artifact from different
        // modules or invocation scopes before projecting any roots.
        if let Ok(artifact) = artifact.as_ref() {
            let canonical: TerminalExecutionView<'_> = artifact.view().into();
            if !canonical.same_custody(view) {
                return Err(vec![Diagnostic::error(
                    "application roots and receipt belong to different artifacts or invocations",
                ).with_refusal_kind(diagnostics::PsiRefusalKind::ArtifactCodecInvalid)]);
            }
        }

        let module = view.module();
        let mut roots = match &self.composition {
            Some(composition) => {
                let extra = usize::from(composition.physical_adapter.is_some());
                Vec::with_capacity(1 + extra)
            }
            None => Vec::new(),
        };
        if let Some(composition) = &self.composition {
            roots.push(project_root(module, provenance, entry));
            if let Some(callbacks) = composition.callbacks {
                roots.extend(callbacks.retained_roots(module).map(|root| {
                    let root = root.map_err(|reason| {
                        vec![
                            Diagnostic::error(format!("callback composition root: {reason}"))
                                .with_refusal_kind(
                                    diagnostics::PsiRefusalKind::ArtifactCodecInvalid,
                                ),
                        ]
                    })?;
                    Ok(TerminalAdmissionRoot {
                        machine: root.machine,
                        provenance: provenance.for_root(
                            module,
                            root.machine,
                            root.name.map(|name| (name, root.span)),
                        ),
                    })
                }));
            }
            if let Some(adapter) = &composition.physical_adapter {
                roots.push(project_root(module, provenance, adapter));
            }
        }
        Ok(AttachedApplicationRoots {
            roots,
            entry_receipt: self
                .entry_identity
                .map(|identity| ProgramEntryReceiptRequest {
                    entry,
                    identity,
                    artifact,
                }),
        })
    }
}

fn project_root(
    module: &terminal_psi::TerminalModule,
    provenance: &TerminalMachineProvenance,
    declaration: &PreparedNominalRoot,
) -> Result<TerminalAdmissionRoot, Vec<Diagnostic>> {
    let entry = declaration
        .resolve(module)
        .map_err(|reason| entry_diagnostics(reason.into()))?;
    Ok(TerminalAdmissionRoot {
        machine: entry.id,
        provenance: provenance.for_root(
            module,
            entry.id,
            declaration
                .diagnostic_name()
                .map(|(name, span)| (name, span.or_else(|| provenance.source_span(entry.id)))),
        ),
    })
}
