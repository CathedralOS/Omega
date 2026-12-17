//! Read-only display queries for a source-produced Psi module. Keep its own
//! checked correspondence alive only while the caller inspects this product.

use crate::driver::judge_lowered_source::SourcePublication;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::SourceRecordCorrespondence;
use crate::{PublishedPsi, StageSource, publish_product_source};
#[cfg(feature = "legacy-typed-trees")]
use checked_program_to_psi::AcceptedTerminalSource;
use diagnostics::Diagnostic;
use semantic_vocabulary::{BlockId, MachineId, OperationId, StructuralTypeId};
use source_text::{SourcePosition, SourceSpan};
use std::sync::Arc;

pub struct SourceInspection {
    artifact: PublishedPsi,
    publication: Arc<SourcePublication>,
}

pub struct InspectionLocation<'source> {
    pub path: &'source str,
    pub position: SourcePosition,
}

/// Apply exactly the same publication and dependency checks as a Psi compile.
pub fn inspect_with_origins(source: StageSource<'_>) -> Result<SourceInspection, Vec<Diagnostic>> {
    inspect_with_origins_and_timings(source, &mut Default::default())
}

/// Return the same checked source with the caller's opt-in phase measurements.
pub fn inspect_with_origins_and_timings(
    source: StageSource<'_>,
    timings: &mut crate::CompileTimings,
) -> Result<SourceInspection, Vec<Diagnostic>> {
    let product = publish_product_source(source, None, None, timings)?;
    crate::admit_portable(&product.checked, product.unavailable)?;
    Ok(SourceInspection {
        artifact: product.artifact,
        publication: product.checked.terminal_publication,
    })
}

impl SourceInspection {
    pub fn module(&self) -> &terminal_psi::Psi {
        self.artifact.semantic_module()
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn accepted(&self) -> Option<&AcceptedTerminalSource> {
        self.publication.accepted().ok()
    }

    pub fn machine_name(&self, machine: MachineId) -> Option<&str> {
        #[cfg(feature = "legacy-typed-trees")]
        {
            let names = self
                .accepted()?
                .closure()
                .elaboration()
                .names
                .get(machine)?;
            Some(&names.machine)
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            let _ = machine;
            None
        }
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn record(&self, id: StructuralTypeId) -> Option<&SourceRecordCorrespondence> {
        // Lowering visits records in ID order and skips structural carriers
        // without nominal declarations (arrays, byte sequences, references).
        let rows = self.accepted()?.source_records();
        let index = rows.binary_search_by_key(&id, |row| row.record).ok()?;
        rows.get(index)
    }

    pub fn record_name(&self, id: StructuralTypeId) -> Option<&str> {
        #[cfg(feature = "legacy-typed-trees")]
        {
            let declaration = self.record(id)?.declaration;
            Some(self.accepted()?.source().symbols.name(declaration))
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            let _ = id;
            None
        }
    }

    pub fn field_name(&self, id: StructuralTypeId, ordinal: usize) -> Option<&str> {
        #[cfg(feature = "legacy-typed-trees")]
        {
            let field = self
                .module()
                .structural_type(id)?
                .shape
                .record_fields()?
                .get(ordinal)?;
            let rows = &self.record(id)?.fields;
            let source = rows
                .get(ordinal)
                .filter(|row| row.field == field.id)
                .or_else(|| rows.iter().find(|row| row.field == field.id))?;
            Some(self.accepted()?.source().symbols.name(source.declaration))
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            let _ = (id, ordinal);
            None
        }
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn location(&self, span: SourceSpan) -> Option<InspectionLocation<'_>> {
        let symbols = &self.accepted()?.source().symbols;
        let file = symbols.source_file(span)?;
        file.source.get(span.span.start..span.span.end)?;
        Some(InspectionLocation {
            path: symbols.source_logical_filename(span.source_id)?.ok()?,
            position: SourcePosition::of(&file.source, span.span.start),
        })
    }

    pub fn record_location(&self, id: StructuralTypeId) -> Option<InspectionLocation<'_>> {
        #[cfg(feature = "legacy-typed-trees")]
        {
            let declaration = self.record(id)?.declaration;
            let symbols = &self.accepted()?.source().symbols;
            self.location(symbols.symbol_provenance_source_span(declaration)?)
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            let _ = id;
            None
        }
    }

    pub fn block_location(
        &self,
        machine: MachineId,
        block: BlockId,
    ) -> Option<InspectionLocation<'_>> {
        #[cfg(feature = "legacy-typed-trees")]
        {
            let sources = self
                .accepted()?
                .closure()
                .elaboration()
                .sources
                .get(machine)?;
            self.location(sources.blocks.get(block)?.authored_span()?)
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            let _ = (machine, block);
            None
        }
    }

    pub fn operation_location(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<InspectionLocation<'_>> {
        #[cfg(feature = "legacy-typed-trees")]
        {
            let sources = self
                .accepted()?
                .closure()
                .elaboration()
                .sources
                .get(machine)?;
            self.location(sources.operations.get(operation)?.authored_span()?)
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            let _ = (machine, operation);
            None
        }
    }

    pub fn unique_source_path(&self, path: &str) -> bool {
        #[cfg(feature = "legacy-typed-trees")]
        {
            let Some(files) = self
                .accepted()
                .and_then(|accepted| accepted.source().symbols.source_map())
            else {
                return false;
            };
            files
                .selected_files()
                .filter(|file| files.logical_filename(file.source_id) == Some(Ok(path)))
                .take(2)
                .count()
                == 1
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            let _ = path;
            false
        }
    }

    /// Physical lines in selected user Product files, including dependencies.
    pub fn source_lines(&self) -> Option<u64> {
        #[cfg(feature = "legacy-typed-trees")]
        {
            let sources = self.accepted()?.source().symbols.source_map()?;
            sources
                .selected_files()
                .filter(|file| {
                    !file.origin.is_toolchain()
                        && file.dependency_scope == source_provenance::DependencyScope::Product
                })
                .try_fold(0_u64, |total, file| {
                    total.checked_add(file.source.lines().count() as u64)
                })
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            None
        }
    }
}
