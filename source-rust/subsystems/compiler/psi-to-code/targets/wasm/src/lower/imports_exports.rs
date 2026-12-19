// Admits explicit Wasm imports from `AdmittedNativeProviders` (deduplicated by `(module, name)`) and collects foreign shared-library exports.

use diagnostics::Diagnostic;
use provider_admission::AdmittedNativeProviders;
use semantic_vocabulary::{BoundaryMachineId, ForeignLocatorCandidate, MachineId};
use target::{ExecutableImageEmissionRequest, ForeignSharedLibraryExportTarget, NativeTarget};
use target_vocabulary::{BoundarySettlementRealization, NormalizedForeignCallMechanism};
use terminal_psi::{BoundaryMachineResult, BoundaryParameterKind, TerminalModule};
use terminal_semantics::inhabitation::{Inhabitation, Status, TerminalContracts};

use crate::wasm::codec::{FuncType, Import, ImportDesc, ValType};
use crate::wasm::lower::scalar::scalar_to_val_type;
use crate::wasm::validate::ExpectedWasmImport;

#[derive(Debug, Clone)]
pub struct AdmittedWasmImport {
    pub boundary_id: BoundaryMachineId,
    pub module: String,
    pub name: String,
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
        providers: &AdmittedNativeProviders<'_>,
        module: &TerminalModule,
        native_target: &NativeTarget,
        types: &mut Vec<FuncType>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut plan = Self::default();
        let is_memory64 = native_target.pointer_size == 8;
        let mut inhabitation_state: Option<Option<Inhabitation>> = None;

        for settlement in &providers.settlements {
            if let BoundarySettlementRealization::NormalizedForeignCall(binding) =
                &settlement.realization
            {
                if matches!(
                    binding.mechanism,
                    NormalizedForeignCallMechanism::FixedActivation(_)
                ) || plan.by_boundary.contains_key(&settlement.boundary)
                {
                    continue;
                }
                if let Some(locator) = binding.foreign_import_locator() {
                    let (mod_name, field_name) = match locator.locator() {
                        ForeignLocatorCandidate::WasmImport { module, name } => (
                            core::str::from_utf8(module)
                                .map_err(|_| {
                                    vec![Diagnostic::error(
                                        "wasm import module name is not valid UTF-8",
                                    )]
                                })?
                                .to_owned(),
                            core::str::from_utf8(name)
                                .map_err(|_| {
                                    vec![Diagnostic::error(
                                        "wasm import field name is not valid UTF-8",
                                    )]
                                })?
                                .to_owned(),
                        ),
                        other @ ForeignLocatorCandidate::PeByName { .. }
                        | other @ ForeignLocatorCandidate::PeByOrdinal { .. }
                        | other @ ForeignLocatorCandidate::ElfVersioned { .. }
                        | other @ ForeignLocatorCandidate::MachODylibSymbol { .. } => {
                            return Err(vec![Diagnostic::error(format!(
                                "wasm target cannot admit non-wasm foreign locator {other:?}"
                            ))]);
                        }
                    };
                    let sig = func_type_for_boundary(
                        settlement.boundary,
                        module,
                        is_memory64,
                        &mut inhabitation_state,
                    );
                    plan.push_import(settlement.boundary, mod_name, field_name, sig, types);
                }
            }
        }

        Ok(plan)
    }

    fn push_import(
        &mut self,
        boundary_id: BoundaryMachineId,
        module: String,
        name: String,
        sig: FuncType,
        types: &mut Vec<FuncType>,
    ) {
        if self.by_boundary.contains_key(&boundary_id) {
            return;
        }
        let func_idx = match self.by_module_name.binary_search_by(|&existing_idx| {
            let existing = &self.imports[existing_idx as usize];
            existing
                .module
                .as_str()
                .cmp(module.as_str())
                .then_with(|| existing.name.as_str().cmp(name.as_str()))
        }) {
            Ok(pos) => self.by_module_name[pos],
            Err(insert_at) => {
                let type_idx = intern_type_ref(types, &sig);
                let fidx = self.imports.len() as u32;
                self.imports.push(Import {
                    module: module.clone(),
                    name: name.clone(),
                    desc: ImportDesc::Func(type_idx),
                });
                self.expected_imports.push(ExpectedWasmImport {
                    module: module.clone(),
                    name: name.clone(),
                    params: sig.params.clone(),
                    results: sig.results.clone(),
                });
                self.by_module_name.insert(insert_at, fidx);
                fidx
            }
        };

        let entry_idx = self.entries.len();
        self.entries.push(AdmittedWasmImport {
            boundary_id,
            module,
            name,
            sig,
            func_idx,
        });
        self.by_boundary.insert(boundary_id, entry_idx);
    }

    pub fn get_by_boundary(&self, boundary: BoundaryMachineId) -> Option<&AdmittedWasmImport> {
        self.by_boundary
            .get(&boundary)
            .map(|&idx| &self.entries[idx])
    }

    pub fn proc_exit_func(&self) -> Option<u32> {
        self.find_func_by_module_name("wasi_snapshot_preview1", "proc_exit")
            .or_else(|| self.find_func_by_module_name("wasi_unstable", "proc_exit"))
    }

    fn find_func_by_module_name(&self, module: &str, name: &str) -> Option<u32> {
        self.by_module_name
            .binary_search_by(|&existing_idx| {
                let existing = &self.imports[existing_idx as usize];
                existing
                    .module
                    .as_str()
                    .cmp(module)
                    .then_with(|| existing.name.as_str().cmp(name))
            })
            .ok()
            .map(|entry_index| self.by_module_name[entry_index])
    }
}

pub fn intern_type_vec(types: &mut Vec<FuncType>, sig: FuncType) -> u32 {
    if let Some(pos) = types.iter().position(|t| t == &sig) {
        pos as u32
    } else {
        let pos = types.len() as u32;
        types.push(sig);
        pos
    }
}

pub fn intern_type_ref(types: &mut Vec<FuncType>, sig: &FuncType) -> u32 {
    if let Some(pos) = types.iter().position(|t| t == sig) {
        pos as u32
    } else {
        let pos = types.len() as u32;
        types.push(sig.clone());
        pos
    }
}

fn func_type_for_boundary(
    boundary_id: BoundaryMachineId,
    module: &TerminalModule,
    is_memory64: bool,
    inhabitation_state: &mut Option<Option<Inhabitation>>,
) -> FuncType {
    let mut params = Vec::new();
    let mut results = Vec::new();
    let addr_ty = if is_memory64 {
        ValType::I64
    } else {
        ValType::I32
    };

    if let Some(bm) = module.boundary_machine(boundary_id) {
        params.reserve(
            bm.parameter_order.len()
                + usize::from(matches!(bm.result, BoundaryMachineResult::Structural(_))),
        );
        let mut scalar_iter = bm.scalar_parameters.iter().copied();
        for kind in &bm.parameter_order {
            match kind {
                BoundaryParameterKind::Scalar => {
                    let s = scalar_iter.next();
                    params.push(
                        s.map(|sc| scalar_to_val_type(sc, is_memory64))
                            .unwrap_or(ValType::I32),
                    );
                }
                BoundaryParameterKind::Structural => {
                    params.push(addr_ty);
                }
            }
        }
        match &bm.result {
            BoundaryMachineResult::Unit => {}
            BoundaryMachineResult::Scalar(q) => {
                results.push(scalar_to_val_type(q.scalar_type, is_memory64));
            }
            BoundaryMachineResult::Structural(q) => {
                let inhabitation = inhabitation_state.get_or_insert_with(|| {
                    let contracts = TerminalContracts::new(&module.types.structural_types);
                    Inhabitation::prepare(&contracts).ok()
                });
                let uninhabited = inhabitation
                    .as_ref()
                    .is_some_and(|inh| inh.status(q.structural_type) == Status::ProvedEmpty);
                if !uninhabited {
                    // Wasm C ABI returns pointer to sret or scalar result
                    params.push(addr_ty);
                }
            }
        }
    }

    FuncType { params, results }
}

/// Planned exports for the Wasm module.
#[derive(Debug, Clone)]
pub struct WasmExportSpec {
    pub export_name: String,
    pub machine_id: MachineId,
}

pub fn collect_foreign_exports(
    image_request: &ExecutableImageEmissionRequest,
) -> Vec<WasmExportSpec> {
    let ExecutableImageEmissionRequest::ForeignSharedLibrary(shared) = image_request else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(shared.exports.len());
    for exp in &shared.exports {
        if let ForeignSharedLibraryExportTarget::Function { machine_id } = exp.target
            && let Some(mid) = MachineId::new(machine_id)
            && let Ok(name) = core::str::from_utf8(&exp.export_name)
        {
            out.push(WasmExportSpec {
                export_name: name.to_owned(),
                machine_id: mid,
            });
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn import_plan_deduplicates_module_name_and_finds_proc_exit_via_binary_search() {
        let mut plan = WasmImportPlan::default();
        let mut types = Vec::new();
        let exit_sig = FuncType {
            params: vec![ValType::I32],
            results: vec![],
        };
        let b1 = BoundaryMachineId::new(1).unwrap();
        let b2 = BoundaryMachineId::new(2).unwrap();
        let b3 = BoundaryMachineId::new(3).unwrap();

        plan.push_import(
            b1,
            "env".to_owned(),
            "log".to_owned(),
            exit_sig.clone(),
            &mut types,
        );
        plan.push_import(
            b2,
            "env".to_owned(),
            "log".to_owned(),
            exit_sig.clone(),
            &mut types,
        );
        plan.push_import(
            b3,
            "wasi_snapshot_preview1".to_owned(),
            "proc_exit".to_owned(),
            exit_sig,
            &mut types,
        );

        assert_eq!(plan.imports.len(), 2);
        assert_eq!(plan.entries.len(), 3);
        assert_eq!(plan.get_by_boundary(b1).unwrap().func_idx, 0);
        assert_eq!(plan.get_by_boundary(b2).unwrap().func_idx, 0);
        assert_eq!(plan.proc_exit_func(), Some(1));
        assert_eq!(types.len(), 1);
    }

    #[test]
    fn import_plan_indexed_lookup_handles_unsorted_inserts_and_wasi_unstable_fallback() {
        let mut plan = WasmImportPlan::default();
        let mut types = Vec::new();
        let exit_sig = FuncType {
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
            "wasi_unstable".to_owned(),
            "proc_exit".to_owned(),
            exit_sig.clone(),
            &mut types,
        );
        plan.push_import(
            b2,
            "env".to_owned(),
            "zeta".to_owned(),
            exit_sig.clone(),
            &mut types,
        );
        plan.push_import(
            b3,
            "env".to_owned(),
            "alpha".to_owned(),
            exit_sig.clone(),
            &mut types,
        );
        // Duplicate boundary ID is ignored fail-closed.
        plan.push_import(
            b3,
            "env".to_owned(),
            "ignored".to_owned(),
            exit_sig.clone(),
            &mut types,
        );
        // Duplicate (module, name) on a new boundary shares the existing func_idx.
        plan.push_import(
            b4,
            "env".to_owned(),
            "alpha".to_owned(),
            exit_sig,
            &mut types,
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
