//! Emit previously admitted stack signatures and host import roles.
use crate::wasm::codec::{FuncType, Import, ImportDesc, ValType};
use crate::wasm::lower::scalar::scalar_to_val_type;
use crate::wasm::validate::ExpectedWasmImport;
use diagnostics::Diagnostic;
use host_provider_inputs::wasm::StackParameter;
use host_provider_inputs::wasm::WasmProvider;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use target::{ExecutableImageEmissionRequest, ForeignSharedLibraryExportTarget, NativeTarget};

use std::sync::Arc;

#[derive(Debug, Clone)]
pub struct AdmittedWasmImport {
    pub boundary_id: BoundaryMachineId,
    pub module: Arc<str>,
    pub name: Arc<str>,
    pub sig: FuncType,
    pub func_idx: u32,
}

#[derive(Debug, Clone, Default)]
pub struct WasmImportPlan {
    pub imports: Vec<Import>, // Deduplicated Section 2 Wasm imports in insertion order.
    pub expected_imports: Vec<ExpectedWasmImport>, // 1:1 with `imports`; passed to the binary validator.
    pub entries: Vec<AdmittedWasmImport>, // Per-boundary entries; multiple boundaries may alias one `func_idx`.
    by_boundary: crate::wasm::id_table::FlatIdMap<BoundaryMachineId, usize>,
    /// Indices into `self.imports`, sorted by `(imports[idx].module, imports[idx].name)`.
    by_module_name: Vec<u32>,
}

impl WasmImportPlan {
    pub fn build(
        body: &target_lowering::stack::StackBodyPlan<'_>,
        native_target: &NativeTarget,
        types: &mut Vec<FuncType>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut plan = Self::default();
        let memory64 = native_target.pointer_size == 8;
        for import in body.abi().imports() {
            let params = import
                .parameters
                .iter()
                .map(|parameter| match parameter {
                    StackParameter::Scalar(scalar) => scalar_to_val_type(*scalar, memory64),
                    StackParameter::Address => {
                        if memory64 {
                            ValType::I64
                        } else {
                            ValType::I32
                        }
                    }
                })
                .collect();
            let results = import
                .result
                .into_iter()
                .map(|scalar| scalar_to_val_type(scalar, memory64))
                .collect();
            let signature = FuncType { params, results };
            if import.provider.process_exit.is_some()
                && (signature.params != [ValType::I32] || !signature.results.is_empty())
            {
                return Err(vec![Diagnostic::error(
                    "process exit requires one i32 parameter and no results",
                )]);
            }
            plan.push_import(
                import.boundary,
                Arc::clone(&import.module),
                Arc::clone(&import.name),
                signature,
                types,
                import.provider,
            );
        }
        Ok(plan)
    }

    fn push_import(
        &mut self,
        boundary_id: BoundaryMachineId,
        module: Arc<str>,
        name: Arc<str>,
        sig: FuncType,
        types: &mut Vec<FuncType>,
        provider: WasmProvider,
    ) {
        if self.by_boundary.contains_key(&boundary_id) {
            return;
        }
        let func_idx = match self.by_module_name.binary_search_by(|&existing_idx| {
            let existing = &self.imports[existing_idx as usize];
            existing
                .module
                .as_ref()
                .cmp(module.as_ref())
                .then_with(|| existing.name.as_ref().cmp(name.as_ref()))
        }) {
            Ok(position) => self.by_module_name[position],
            Err(insert_at) => {
                let type_index = intern_type_ref(types, &sig);
                let fidx = self.imports.len() as u32;
                self.imports.push(Import {
                    provider,
                    module: Arc::clone(&module),
                    name: Arc::clone(&name),
                    desc: ImportDesc::Func(type_index),
                });
                self.expected_imports.push(ExpectedWasmImport {
                    module: Arc::clone(&module),
                    name: Arc::clone(&name),
                    params: sig.params.clone(),
                    results: sig.results.clone(),
                });
                self.by_module_name.insert(insert_at, fidx);
                fidx
            }
        };

        let entry_index = self.entries.len();
        self.entries.push(AdmittedWasmImport {
            boundary_id,
            module,
            name,
            sig,
            func_idx,
        });
        self.by_boundary.insert(boundary_id, entry_index);
    }

    pub fn get_by_boundary(&self, boundary: BoundaryMachineId) -> Option<&AdmittedWasmImport> {
        self.by_boundary
            .get(&boundary)
            .map(|&entry_index| &self.entries[entry_index])
    }

    pub fn proc_exit_func(&self) -> Option<u32> {
        self.imports
            .iter()
            .enumerate()
            .filter_map(|(index, import)| {
                import
                    .provider
                    .process_exit
                    .map(|priority| (priority, index))
            })
            .min()
            .map(|(_, index)| index as u32)
    }
}

pub fn intern_type_vec(types: &mut Vec<FuncType>, signature: FuncType) -> u32 {
    if let Some(position) = types.iter().position(|existing| existing == &signature) {
        position as u32
    } else {
        let position = types.len() as u32;
        types.push(signature);
        position
    }
}

pub fn intern_type_ref(types: &mut Vec<FuncType>, signature: &FuncType) -> u32 {
    if let Some(position) = types.iter().position(|existing| existing == signature) {
        position as u32
    } else {
        let position = types.len() as u32;
        types.push(signature.clone());
        position
    }
}

/// Planned exports for the Wasm module.
#[derive(Debug, Clone)]
pub struct WasmExportSpec {
    pub export_name: Arc<str>,
    pub machine_id: MachineId,
}

pub fn collect_foreign_exports(
    image_request: &ExecutableImageEmissionRequest,
) -> Vec<WasmExportSpec> {
    let ExecutableImageEmissionRequest::ForeignSharedLibrary(shared) = image_request else {
        return Vec::new();
    };
    let mut wasm_export_specifications = Vec::with_capacity(shared.exports.len());
    for exp in &shared.exports {
        if let ForeignSharedLibraryExportTarget::Function { machine_id } = exp.target
            && let Some(mid) = MachineId::new(machine_id)
            && let Ok(name) = core::str::from_utf8(&exp.export_name)
        {
            wasm_export_specifications.push(WasmExportSpec {
                export_name: Arc::from(name),
                machine_id: mid,
            });
        }
    }
    wasm_export_specifications
}

pub fn collect_provider_exports(
    provider_exports: &[target::WasmProviderExport],
) -> Result<Vec<WasmExportSpec>, Vec<Diagnostic>> {
    let mut wasm_export_specifications = Vec::with_capacity(provider_exports.len());
    for export in provider_exports {
        let Some(machine_id) = MachineId::new(export.machine_id) else {
            return Err(vec![Diagnostic::error(format!(
                "WebAssembly provider export `{}` has an invalid machine identity",
                export.export_name
            ))]);
        };
        wasm_export_specifications.push(WasmExportSpec {
            export_name: Arc::from(export.export_name.as_str()),
            machine_id,
        });
    }
    Ok(wasm_export_specifications)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn import_plan_deduplicates_module_name_and_finds_proc_exit_via_binary_search() {
        let mut plan = WasmImportPlan::default();
        let mut types = Vec::new();
        let exit_signature = FuncType {
            params: vec![ValType::I32],
            results: vec![],
        };
        let boundary_machine_1 = BoundaryMachineId::new(1).unwrap();
        let boundary_machine_2 = BoundaryMachineId::new(2).unwrap();
        let boundary_machine_3 = BoundaryMachineId::new(3).unwrap();

        plan.push_import(
            boundary_machine_1,
            std::sync::Arc::from("env"),
            std::sync::Arc::from("log"),
            exit_signature.clone(),
            &mut types,
            WasmProvider::for_import("env", "log"),
        );
        plan.push_import(
            boundary_machine_2,
            std::sync::Arc::from("env"),
            std::sync::Arc::from("log"),
            exit_signature.clone(),
            &mut types,
            WasmProvider::for_import("env", "log"),
        );
        plan.push_import(
            boundary_machine_3,
            std::sync::Arc::from("wasi_snapshot_preview1"),
            std::sync::Arc::from("proc_exit"),
            exit_signature,
            &mut types,
            WasmProvider::for_import("wasi_snapshot_preview1", "proc_exit"),
        );

        assert_eq!(plan.imports.len(), 2);
        assert_eq!(plan.entries.len(), 3);
        assert_eq!(
            plan.get_by_boundary(boundary_machine_1).unwrap().func_idx,
            0
        );
        assert_eq!(
            plan.get_by_boundary(boundary_machine_2).unwrap().func_idx,
            0
        );
        assert_eq!(plan.proc_exit_func(), Some(1));
        assert_eq!(types.len(), 1);
    }

    #[test]
    fn import_plan_indexed_lookup_handles_unsorted_inserts_and_wasi_unstable_fallback() {
        let mut plan = WasmImportPlan::default();
        let mut types = Vec::new();
        let exit_signature = FuncType {
            params: vec![ValType::I32],
            results: vec![],
        };
        let b1 = BoundaryMachineId::new(10).unwrap();
        let b2 = BoundaryMachineId::new(20).unwrap();
        let b3 = BoundaryMachineId::new(30).unwrap();
        let b4 = BoundaryMachineId::new(40).unwrap();

        // Insert out of lexicographical order to exercise index insertion and lookup.
        plan.push_import(
            b1,
            std::sync::Arc::from("wasi_unstable"),
            std::sync::Arc::from("proc_exit"),
            exit_signature.clone(),
            &mut types,
            WasmProvider::for_import("wasi_unstable", "proc_exit"),
        );
        plan.push_import(
            b2,
            std::sync::Arc::from("env"),
            std::sync::Arc::from("zeta"),
            exit_signature.clone(),
            &mut types,
            WasmProvider::for_import("env", "zeta"),
        );
        plan.push_import(
            b3,
            std::sync::Arc::from("env"),
            std::sync::Arc::from("alpha"),
            exit_signature.clone(),
            &mut types,
            WasmProvider::for_import("env", "alpha"),
        );
        // Duplicate boundary ID is ignored fail-closed.
        plan.push_import(
            b3,
            std::sync::Arc::from("env"),
            std::sync::Arc::from("ignored"),
            exit_signature.clone(),
            &mut types,
            WasmProvider::for_import("env", "ignored"),
        );
        // Duplicate (module, name) on a new boundary shares the existing func_idx.
        plan.push_import(
            b4,
            std::sync::Arc::from("env"),
            std::sync::Arc::from("alpha"),
            exit_signature,
            &mut types,
            WasmProvider::for_import("env", "alpha"),
        );

        assert_eq!(plan.imports.len(), 3);
        assert_eq!(plan.entries.len(), 4);
        assert_eq!(plan.proc_exit_func(), Some(0));
        assert_eq!(plan.get_by_boundary(b1).unwrap().func_idx, 0);
        assert_eq!(plan.get_by_boundary(b2).unwrap().func_idx, 1);
        assert_eq!(plan.get_by_boundary(b3).unwrap().func_idx, 2);
        assert_eq!(plan.get_by_boundary(b4).unwrap().func_idx, 2);
        assert_eq!(plan.by_module_name, vec![2, 1, 0]);
    }
}
