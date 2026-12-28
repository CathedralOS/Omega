// Inspects a planned Product with source-origin tables attached so analysis tools can map Psi IDs back to source locations without emitting native code.

use super::{InspectTerminalError, inspection_workspace};
use crate::commands::compile::print_phases;
use artifacts::compile_timings::CompileTimings;
use omega_source::analysis::{Location, Origins};
use package_manager::project::{ProjectInput, RootBuildInputs, open_products};
use semantic_vocabulary::{BlockId, MachineId, OperationId, StructuralTypeId};
use std::path::Path;
use target::TargetProfile;

pub struct SourceInspection(compiler::SourceInspection);

impl SourceInspection {
    pub fn module(&self) -> &terminal_psi::Psi {
        self.0.module()
    }
}

pub fn inspect_source_with_origins(
    root_path: &Path,
    profile: TargetProfile,
    timed: bool,
    product_ready: impl FnOnce(),
) -> Result<SourceInspection, InspectTerminalError> {
    let scratch = inspection_workspace()?;
    // File preserves the project's lock and lets the package manager settle
    // all Build stages before we ask for the selected Product.
    let products = open_products(
        ProjectInput::File(root_path),
        &[profile],
        false,
        timed,
        scratch.path(),
        RootBuildInputs::default(),
    )
    .map_err(InspectTerminalError::Diagnostics)?;
    let (product, opening) = products
        .into_single()
        .map_err(InspectTerminalError::Diagnostics)?;
    if timed {
        print_phases("Open", &opening);
        print_phases("Build", product.timings());
        print_phases("Dependency Builds", product.dependency_timings());
        print_phases("Dependency Handoff", product.handoff_timings());
    }
    product
        .with_final_source(profile, |source| {
            product_ready();
            let mut timings = if timed {
                CompileTimings::enabled()
            } else {
                CompileTimings::default()
            };
            let result = compiler::inspect_with_origins(source, &mut timings);
            if timed {
                // Keep completed phases even if the product was refused.
                print_phases("Product", &timings);
            }
            result
        })
        .map(SourceInspection)
        .map_err(InspectTerminalError::Diagnostics)
}

fn location(site: compiler::InspectionLocation<'_>) -> Option<Location> {
    Some(Location {
        path: site.path.to_owned(),
        line: site.position.line.try_into().ok()?,
        column: site.position.column.try_into().ok()?,
    })
}

impl Origins for SourceInspection {
    fn unique_source_path(&self, path: &str) -> bool {
        self.0.unique_source_path(path)
    }

    fn checked_rankings(&self) -> bool {
        true
    }

    fn machine_name(&self, machine_id: MachineId) -> Option<String> {
        self.0.machine_name(machine_id).map(str::to_owned)
    }

    fn record_name(&self, structural_type_id: StructuralTypeId) -> Option<String> {
        self.0.record_name(structural_type_id).map(str::to_owned)
    }

    fn field_name(&self, structural_type_id: StructuralTypeId, ordinal: usize) -> Option<String> {
        self.0
            .field_name(structural_type_id, ordinal)
            .map(str::to_owned)
    }

    fn record_location(&self, structural_type_id: StructuralTypeId) -> Option<Location> {
        location(self.0.record_location(structural_type_id)?)
    }

    fn block_location(&self, machine: MachineId, block: BlockId) -> Option<Location> {
        location(self.0.block_location(machine, block)?)
    }

    fn operation_location(&self, machine: MachineId, operation: OperationId) -> Option<Location> {
        location(self.0.operation_location(machine, operation)?)
    }

    fn source_lines(&self) -> Option<u64> {
        self.0.source_lines()
    }
}

#[test]
fn transient_origins_refer_to_the_ordinary_psi_module() {
    worker_budget::within_budget(|| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/analyze/layout/run/nested/main.omg");
        let ordinary = super::inspect_source(&root, Some("linux_x86_64"), None).unwrap();
        let profile = TargetProfile::from_omega_target_name(Some("linux_x86_64")).unwrap();
        let inspection = inspect_source_with_origins(&root, profile, false, || {}).unwrap();
        let module = inspection.module();
        assert_eq!(module, ordinary.artifact.semantic_module());
        assert!(ordinary.artifact.debug_bytes().is_none());

        let reading = module
            .types
            .structural_types
            .iter()
            .find(|row| inspection.record_name(row.id).as_deref() == Some("Reading"))
            .expect("nested record");
        let site = inspection.record_location(reading.id).unwrap();
        assert_eq!(site.path, "main.omg");
        assert!(inspection.unique_source_path(&site.path));
        assert!(!inspection.unique_source_path("missing.omg"));
        assert_eq!((site.line, site.column), (6, 6));
        assert_eq!(
            inspection.field_name(reading.id, 3).as_deref(),
            Some("middle")
        );
        assert_eq!(inspection.field_name(reading.id, 6), None);
        let lines = std::fs::read_to_string(root).unwrap().lines().count();
        assert_eq!(inspection.source_lines(), Some(lines as u64));

        let main_machine = module
            .machines
            .iter()
            .find(|machine| inspection.machine_name(machine.id).as_deref() == Some("main"))
            .expect("main machine");
        assert!(
            main_machine
                .blocks
                .iter()
                .flat_map(|block| &block.operations)
                .any(|operation| inspection
                    .operation_location(main_machine.id, operation.id)
                    .is_some_and(|site| site.path == "main.omg" && site.line >= 16))
        );
    });
}
