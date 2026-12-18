// Read-only display queries over a source-produced Psi module, applying the same
// publication and dependency checks as a normal compile.

use crate::{PublishedPsi, StageSource, publish_product_source};
use diagnostics::Diagnostic;
use semantic_vocabulary::{BlockId, MachineId, OperationId, StructuralTypeId};
use source_text::SourcePosition;

pub struct SourceInspection {
    artifact: PublishedPsi,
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
    })
}

impl SourceInspection {
    pub fn module(&self) -> &terminal_psi::Psi {
        self.artifact.semantic_module()
    }

    // @Incomplete: Source correspondence tables are not yet attached to `SourceInspection`,
    // so all name, location, path, and line-count queries below currently return empty stubs.
    pub fn machine_name(&self, machine: MachineId) -> Option<&str> {
        {
            let _ = machine;
            None
        }
    }

    pub fn record_name(&self, id: StructuralTypeId) -> Option<&str> {
        {
            let _ = id;
            None
        }
    }

    pub fn field_name(&self, id: StructuralTypeId, ordinal: usize) -> Option<&str> {
        {
            let _ = (id, ordinal);
            None
        }
    }

    pub fn record_location(&self, id: StructuralTypeId) -> Option<InspectionLocation<'_>> {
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
        {
            let _ = (machine, operation);
            None
        }
    }

    pub fn unique_source_path(&self, path: &str) -> bool {
        {
            let _ = path;
            false
        }
    }

    /// Physical lines in selected user Product files, including dependencies.
    pub fn source_lines(&self) -> Option<u64> {
        None
    }
}
