// Read-only display queries over a source-produced Psi module, applying the same
// publication and dependency checks as a normal compile.

use crate::{PublishedPsi, StageSource, publish_product_source};
use diagnostics::Diagnostic;
use semantic_vocabulary::{BlockId, MachineId, OperationId, StructuralTypeId};
use source_text::{SourcePosition, SourceSpan};

pub struct SourceInspection {
    artifact: PublishedPsi,
    summary: Option<std::sync::Arc<checked_program_to_psi::AcceptedTerminalSummary>>,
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
        summary: product.checked.summary,
    })
}

impl SourceInspection {
    pub fn module(&self) -> &terminal_psi::Psi {
        self.artifact.semantic_module()
    }

    fn accepted(&self) -> Option<&checked_program_to_psi::AcceptedTerminalSummary> {
        self.summary.as_deref()
    }

    fn record_span(&self, id: StructuralTypeId) -> Option<SourceSpan> {
        let spans = &self.accepted()?.closure().elaboration().record_spans;
        let index = spans.binary_search_by_key(&id, |row| row.0).ok()?;
        Some(spans[index].1)
    }

    fn location(&self, span: SourceSpan) -> Option<InspectionLocation<'_>> {
        let sources = self.accepted()?.source_map()?;
        let file = sources.get(span.source_id)?;
        file.source.get(span.span.start..span.span.end)?;
        Some(InspectionLocation {
            path: sources.logical_filename(span.source_id)?.ok()?,
            position: SourcePosition::of(&file.source, span.span.start),
        })
    }

    pub fn machine_name(&self, machine: MachineId) -> Option<&str> {
        let names = self
            .accepted()?
            .closure()
            .elaboration()
            .names
            .get(machine)?;
        (!names.machine.is_empty()).then_some(names.machine.as_str())
    }

    pub fn record_name(&self, id: StructuralTypeId) -> Option<&str> {
        let span = self.record_span(id)?;
        let file = self.accepted()?.source_map()?.get(span.source_id)?;
        file.source.get(span.span.start..span.span.end)
    }

    pub fn field_name(&self, id: StructuralTypeId, ordinal: usize) -> Option<&str> {
        let field = self
            .module()
            .structural_type(id)?
            .shape
            .record_fields()?
            .get(ordinal)?;
        self.module().identities.text(field.identity)
    }

    pub fn record_location(&self, id: StructuralTypeId) -> Option<InspectionLocation<'_>> {
        self.location(self.record_span(id)?)
    }

    pub fn block_location(
        &self,
        machine: MachineId,
        block: BlockId,
    ) -> Option<InspectionLocation<'_>> {
        let sources = self
            .accepted()?
            .closure()
            .elaboration()
            .sources
            .get(machine)?;
        self.location(sources.blocks.get(block)?.authored_span()?)
    }

    pub fn operation_location(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<InspectionLocation<'_>> {
        let sources = self
            .accepted()?
            .closure()
            .elaboration()
            .sources
            .get(machine)?;
        self.location(sources.operations.get(operation)?.authored_span()?)
    }

    pub fn unique_source_path(&self, path: &str) -> bool {
        let Some(files) = self.accepted().and_then(|summary| summary.source_map()) else {
            return false;
        };
        files
            .selected_files()
            .filter(|file| files.logical_filename(file.source_id) == Some(Ok(path)))
            .take(2)
            .count()
            == 1
    }

    pub fn source_lines(&self) -> Option<u64> {
        let sources = self.accepted()?.source_map()?;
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
}
