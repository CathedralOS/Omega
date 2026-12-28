// We wrap a validated core `.wasm` module into a zero-external-dependency WebAssembly Component
// Model binary (`\0asm\x0d\x00\x01\x00`) and its companion `.wit` world document for
// `wasm32_wasi_p2`. Because `canon lower` for memory-using WASI imports (and our internal
// `__omega_cabi_mem` helpers) requires the main module's exported `memory` and `cabi_realloc`
// — which only exist AFTER instantiating `main` — we break the circularity with a two-module
// shim pattern:
//   1. Instantiate a tiny shim core module exporting `$imports` (a `funcref` table) and
//      trampoline wrappers `f0..fk` that `call_indirect` into it.
//   2. Instantiate `main`, passing direct `canon lower` / `resource.drop` for scalar imports
//      and the shim trampolines for memory/realloc imports.
//   3. Alias `main`'s `memory` and `cabi_realloc`, perform the deferred `canon lower`s and
//      instantiate the internal `__omega_cabi_mem` helper, then instantiate a fixup module whose
//      active element segment patches `$imports[0..k]` with the real core functions.
//   4. Lift `wasi:cli/run@0.2.0` (for applications) and any WIT exports, and attach the rendered
//      WIT text as a `wit-world` custom section.

// Scope boundary: zero ambient imports. We emit ONLY the WASI 0.2.0 interfaces (and their
// transitive WIT type dependencies) actually referenced by the core module's admitted imports,
// and we keep `__omega_cabi_mem` strictly component-internal so it never leaks into the
// ComponentImport section.

pub mod cabi_realloc;
pub mod model;
pub mod wasi_p2;
pub mod wit;

use crate::wasm::id_table::{FlatMap, FlatSet};

use crate::wasm::codec::{
    ConstExpr, DefinedFunction, ElemSegment, Export, ExportKind, FuncType, Import, ImportDesc,
    Instruction, Limits, MemArg, MemoryType, RefType, TableType, ValType, WasmModule,
};
use crate::wasm::component::model::{
    AliasTarget, CanonOpt, CanonicalDef, ComponentAlias, ComponentBuilder, ComponentExportDef,
    ComponentFuncType, ComponentInstanceDef, ComponentPrimType, ComponentSort, ComponentTypeDef,
    ComponentValType, CoreInstanceDef, CoreSort, DefinedType, ExternName,
};
use crate::wasm::component::wasi_p2::{LoweringKind, PlannedLoweredImport, emit_component_imports};
use crate::wasm::component::wit::{WitExportSpec, WitRecordField, WitType, render_wit_document};

/// Internal component-local linear memory bridge module name used by `wasm32_wasi_p2`
/// adapters (`read_u8`, `read_u32`, `read_u64`, `copy_bytes`). Satisfied purely inside
/// the component via an internal core helper module importing main's `memory`, never
/// emitted as an external ComponentImport.
pub const OMEGA_CABI_MEM_MODULE: &str = "__omega_cabi_mem";

#[derive(Debug, Clone)]
pub struct EmittedComponentOutput {
    pub component_bytes: Vec<u8>, // Validated Component Model binary (`\0asm\x0d\x00\x01\x00`).
    pub wit_text: std::sync::Arc<str>, // Deterministic companion `.wit` world text, also embedded in the `wit-world` custom section.
}

pub fn emit_component_and_wit(
    core_wasm_bytes: &[u8],
    core_imports: &[Import],
    core_types: &[FuncType],
    package_name: &str,
    has_run_export: bool,
    wit_exports: &[WitExportSpec],
    emit_cabi_realloc: bool,
) -> Result<EmittedComponentOutput, String> {
    let mut comp = ComponentBuilder::new();

    // Step 1: Partition internal `__omega_cabi_mem` bridge imports from external component imports
    // so ZERO ambient imports ever reach the ComponentImport section!
    let mut external_core_imports = Vec::with_capacity(core_imports.len());
    let mut cabi_mem_imports: Vec<(std::sync::Arc<str>, std::sync::Arc<str>, FuncType)> =
        Vec::new();
    for imp in core_imports {
        if imp.module.as_ref() == OMEGA_CABI_MEM_MODULE {
            let ImportDesc::Func(tidx) = imp.desc else {
                return Err("__omega_cabi_mem only supports function imports".to_owned());
            };
            let signature = core_types
                .get(tidx as usize)
                .ok_or_else(|| format!("__omega_cabi_mem.`{}` invalid type index", imp.name))?
                .clone();
            cabi_mem_imports.push((imp.module.clone(), imp.name.clone(), signature));
        } else {
            external_core_imports.push(imp.clone());
        }
    }

    let planned: Vec<PlannedLoweredImport> =
        emit_component_imports(&mut comp, &external_core_imports, core_types)?;

    // Partition core imports that require post-main instantiation (`MemoryFunc` WASI lowerings
    // plus any internal `__omega_cabi_mem` helpers needing `main::memory`).
    let mem_slot_indices: Vec<usize> = planned
        .iter()
        .enumerate()
        .filter_map(|(idx, slot)| match slot.kind {
            LoweringKind::MemoryFunc { .. } => Some(idx),
            LoweringKind::ScalarFunc | LoweringKind::ResourceDrop => None,
        })
        .collect();

    let total_shim_slots = mem_slot_indices.len() + cabi_mem_imports.len();
    let mut shim_sigs: Vec<FuncType> = Vec::with_capacity(total_shim_slots);
    for &idx in &mem_slot_indices {
        shim_sigs.push(planned[idx].core_sig.clone());
    }
    for (_, _, signature) in &cabi_mem_imports {
        shim_sigs.push(signature.clone());
    }

    // Step 2: Emit & instantiate the indirect-call shim core module when needed.
    // `MemoryFunc` slots are filled by shim aliases below; `ScalarFunc` and
    // `ResourceDrop` slots are filled directly in Step 3.
    const UNASSIGNED_CORE_FUNC: u32 = u32::MAX;
    let mut slot_core_funcs: Vec<u32> = vec![UNASSIGNED_CORE_FUNC; planned.len()];
    let mut shim_cabi_mem_core_indices = Vec::<u32>::with_capacity(cabi_mem_imports.len());
    let mut shim_table_core_index = None;
    if total_shim_slots > 0 {
        let shim_bytes = build_shim_core_module(&shim_sigs);
        let shim_mod_index = comp.push_core_module(shim_bytes);
        let shim_instance_index = comp.push_core_instance(CoreInstanceDef::Instantiate {
            module_idx: shim_mod_index,
            args: Vec::new(),
        });
        let table_index = comp.push_alias(ComponentAlias {
            sort: ComponentSort::Core(CoreSort::Table),
            target: AliasTarget::CoreExport {
                instance: shim_instance_index,
                name: std::sync::Arc::from("$imports"),
            },
        });
        shim_table_core_index = Some(table_index);
        for (k, &slot_idx) in mem_slot_indices.iter().enumerate() {
            let fn_idx = comp.push_alias(ComponentAlias {
                sort: ComponentSort::Core(CoreSort::Func),
                target: AliasTarget::CoreExport {
                    instance: shim_instance_index,
                    name: format!("f{k}").into(),
                },
            });
            debug_assert_ne!(fn_idx, UNASSIGNED_CORE_FUNC);
            slot_core_funcs[slot_idx] = fn_idx;
        }
        for j in 0..cabi_mem_imports.len() {
            let k = mem_slot_indices.len() + j;
            let fn_idx = comp.push_alias(ComponentAlias {
                sort: ComponentSort::Core(CoreSort::Func),
                target: AliasTarget::CoreExport {
                    instance: shim_instance_index,
                    name: format!("f{k}").into(),
                },
            });
            shim_cabi_mem_core_indices.push(fn_idx);
        }
    }

    // Step 3: Lower scalar WASI/custom imports and resource-drops directly into core func index space.
    for (slot_idx, slot) in planned.iter().enumerate() {
        match slot.kind {
            LoweringKind::ScalarFunc => {
                let core_fn = comp.push_canonical(CanonicalDef::Lower {
                    func_idx: slot.target_idx,
                    opts: Vec::new(),
                });
                debug_assert_ne!(core_fn, UNASSIGNED_CORE_FUNC);
                slot_core_funcs[slot_idx] = core_fn;
            }
            LoweringKind::ResourceDrop => {
                let core_fn = comp.push_canonical(CanonicalDef::ResourceDrop(slot.target_idx));
                debug_assert_ne!(core_fn, UNASSIGNED_CORE_FUNC);
                slot_core_funcs[slot_idx] = core_fn;
            }
            LoweringKind::MemoryFunc { .. } => {}
        }
    }

    // Step 4: Group core imports by their core module string into `CoreInstanceDef::FromExports`.
    let mut by_core_mod = FlatMap::<std::sync::Arc<str>, Vec<(std::sync::Arc<str>, u32)>>::new();
    for (slot_idx, slot) in planned.iter().enumerate() {
        let core_function_index = slot_core_funcs[slot_idx];
        assert_ne!(
            core_function_index, UNASSIGNED_CORE_FUNC,
            "core func for planned import slot"
        );
        by_core_mod
            .or_insert_with(slot.module.clone(), Vec::new)
            .push((slot.name.clone(), core_function_index));
    }
    for ((mod_name, field_name, _), &core_function_index) in cabi_mem_imports
        .iter()
        .zip(shim_cabi_mem_core_indices.iter())
    {
        by_core_mod
            .or_insert_with(mod_name.clone(), Vec::new)
            .push((field_name.clone(), core_function_index));
    }

    let mut instantiate_arguments = Vec::with_capacity(by_core_mod.len());
    for (mod_name, entries) in by_core_mod {
        let exports = entries
            .into_iter()
            .map(|(name, index)| (name, ExportKind::Func, index))
            .collect();
        let argument_instance_index =
            comp.push_core_instance(CoreInstanceDef::FromExports(exports));
        instantiate_arguments.push((mod_name, argument_instance_index));
    }

    // Step 5: Embed and instantiate the main compiled core Wasm module!
    let main_mod_index = comp.push_core_module(core_wasm_bytes.to_vec());
    let main_instance_index = comp.push_core_instance(CoreInstanceDef::Instantiate {
        module_idx: main_mod_index,
        args: instantiate_arguments,
    });

    // Alias linear `memory` and (if present) `cabi_realloc` from main core instance.
    let core_memory_index = comp.push_alias(ComponentAlias {
        sort: ComponentSort::Core(CoreSort::Memory),
        target: AliasTarget::CoreExport {
            instance: main_instance_index,
            name: std::sync::Arc::from("memory"),
        },
    });
    let core_realloc_index = if emit_cabi_realloc {
        Some(comp.push_alias(ComponentAlias {
            sort: ComponentSort::Core(CoreSort::Func),
            target: AliasTarget::CoreExport {
                instance: main_instance_index,
                name: std::sync::Arc::from("cabi_realloc"),
            },
        }))
    } else {
        None
    };

    // Step 6: Lower memory/realloc WASI imports + instantiate internal `__omega_cabi_mem` helper,
    // and populate the shim table via the fixup core module!
    if total_shim_slots > 0 {
        let mut real_shim_funcs = Vec::with_capacity(total_shim_slots);
        for &slot_idx in &mem_slot_indices {
            let slot = &planned[slot_idx];
            let LoweringKind::MemoryFunc {
                needs_realloc,
                needs_utf8,
            } = slot.kind
            else {
                unreachable!();
            };
            let mut opts = vec![CanonOpt::Memory(core_memory_index)];
            if needs_realloc {
                let realloc_index = core_realloc_index.ok_or_else(|| {
                    "cabi_realloc required for WASI P2 lowering but not exported".to_owned()
                })?;
                opts.push(CanonOpt::Realloc(realloc_index));
            }
            if needs_utf8 {
                opts.push(CanonOpt::StringUtf8);
            }
            let real_function_index = comp.push_canonical(CanonicalDef::Lower {
                func_idx: slot.target_idx,
                opts,
            });
            real_shim_funcs.push(real_function_index);
        }

        if !cabi_mem_imports.is_empty() {
            let cabi_mem_bytes = build_cabi_mem_core_module()?;
            let cabi_memory_mod_index = comp.push_core_module(cabi_mem_bytes);
            let canonical_abi_memory_argument_instance =
                comp.push_core_instance(CoreInstanceDef::FromExports(vec![(
                    std::sync::Arc::from("memory"),
                    ExportKind::Memory,
                    core_memory_index,
                )]));
            let canonical_abi_memory_instance =
                comp.push_core_instance(CoreInstanceDef::Instantiate {
                    module_idx: cabi_memory_mod_index,
                    args: vec![(
                        std::sync::Arc::from("mod"),
                        canonical_abi_memory_argument_instance,
                    )],
                });
            for (_, field_name, _) in &cabi_mem_imports {
                let fn_idx = comp.push_alias(ComponentAlias {
                    sort: ComponentSort::Core(CoreSort::Func),
                    target: AliasTarget::CoreExport {
                        instance: canonical_abi_memory_instance,
                        name: field_name.clone(),
                    },
                });
                real_shim_funcs.push(fn_idx);
            }
        }

        let fixup_bytes = build_fixup_core_module(&shim_sigs);
        let fixup_mod_index = comp.push_core_module(fixup_bytes);

        let mut fixup_exports = Vec::with_capacity(1 + real_shim_funcs.len());
        fixup_exports.push((
            std::sync::Arc::from("$imports"),
            ExportKind::Table,
            shim_table_core_index.expect("shim table exists"),
        ));
        for (k, &real_function_index) in real_shim_funcs.iter().enumerate() {
            fixup_exports.push((
                format!("f{k}").into(),
                ExportKind::Func,
                real_function_index,
            ));
        }
        let fixup_argument_instance =
            comp.push_core_instance(CoreInstanceDef::FromExports(fixup_exports));
        let _fixup_inst = comp.push_core_instance(CoreInstanceDef::Instantiate {
            module_idx: fixup_mod_index,
            args: vec![(std::sync::Arc::from("mod"), fixup_argument_instance)],
        });
    }

    // Step 7: Export `wasi:cli/run@0.2.0` for `BuildProduct::Application`.
    if has_run_export {
        let run_result_type = comp.push_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: None,
            err: None,
        }));
        let run_function_type = comp.push_type(ComponentTypeDef::Func(ComponentFuncType {
            params: Vec::new(),
            result: Some(ComponentValType::TypeIdx(run_result_type)),
        }));
        let core_run_index = comp.push_alias(ComponentAlias {
            sort: ComponentSort::Core(CoreSort::Func),
            target: AliasTarget::CoreExport {
                instance: main_instance_index,
                name: std::sync::Arc::from("wasi:cli/run@0.2.0#run"),
            },
        });
        let comp_run_index = comp.push_canonical(CanonicalDef::Lift {
            core_func_idx: core_run_index,
            opts: Vec::new(),
            type_idx: run_function_type,
        });
        let run_instance_index =
            comp.push_component_instance(ComponentInstanceDef::FromExports(vec![(
                ExternName::kebab("run"),
                ComponentSort::Func,
                comp_run_index,
            )]));
        comp.push_export(ComponentExportDef {
            name: ExternName::interface("wasi:cli/run@0.2.0"),
            sort: ComponentSort::Instance,
            idx: run_instance_index,
            ty: None,
        });
    }

    // Step 8: Define WIT types (`list<u8>`, records) and lift/export `wit_exports`.
    if !wit_exports.is_empty() {
        let mut defined_type_indices = FlatMap::<std::sync::Arc<str>, u32>::new();
        let needs_list_u8 = wit_exports.iter().any(|e| {
            e.params.iter().any(|p| uses_list_u8(&p.ty))
                || e.result.as_ref().is_some_and(|(t, _)| uses_list_u8(t))
        });
        if needs_list_u8 {
            let list_type_index = comp.push_type(ComponentTypeDef::Defined(DefinedType::List(
                ComponentValType::Primitive(ComponentPrimType::U8),
            )));
            defined_type_indices.insert(std::sync::Arc::from("__list_u8"), list_type_index);
        }

        let mut records = FlatMap::<std::sync::Arc<str>, &[WitRecordField]>::new();
        for exp in wit_exports {
            for p in &exp.params {
                p.ty.collect_records(&mut records);
            }
            if let Some((ret, _)) = &exp.result {
                ret.collect_records(&mut records);
            }
        }
        // Emit WIT records in topological dependency order; exporting each record type assigns
        // it a component-level type index that downstream records and function signatures reference.
        let mut emitted_records = FlatSet::<std::sync::Arc<str>>::new();
        while emitted_records.len() < records.len() {
            let mut progressed = false;
            for (rec_name, fields) in &records {
                if emitted_records.contains(rec_name) {
                    continue;
                }
                let deps_ready = fields
                    .iter()
                    .all(|f| record_deps_satisfied(&f.ty, &defined_type_indices));
                if !deps_ready {
                    continue;
                }
                let rec_fields: Vec<(std::sync::Arc<str>, ComponentValType)> = fields
                    .iter()
                    .map(|f| {
                        (
                            f.name.clone(),
                            wit::wit_to_component_val_type(&f.ty, &defined_type_indices),
                        )
                    })
                    .collect();
                let local_rec_index =
                    comp.push_type(ComponentTypeDef::Defined(DefinedType::Record(rec_fields)));
                let exported_rec_index = comp.push_export(ComponentExportDef {
                    name: ExternName::kebab(rec_name.clone()),
                    sort: ComponentSort::Type,
                    idx: local_rec_index,
                    ty: None,
                });
                defined_type_indices.insert(rec_name.clone(), exported_rec_index);
                emitted_records.insert(rec_name.clone());
                progressed = true;
            }
            if !progressed {
                return Err("cyclic WIT record definition encountered".to_owned());
            }
        }

        for exp in wit_exports {
            let fn_ty = exp.to_component_func_type(&defined_type_indices);
            let function_type_index = comp.push_type(ComponentTypeDef::Func(fn_ty));
            let core_function_index = comp.push_alias(ComponentAlias {
                sort: ComponentSort::Core(CoreSort::Func),
                target: AliasTarget::CoreExport {
                    instance: main_instance_index,
                    name: exp.core_export_name.clone(),
                },
            });
            let mut opts = Vec::new();
            if exp.needs_memory {
                opts.push(CanonOpt::Memory(core_memory_index));
            }
            if exp.needs_realloc {
                let realloc_index = core_realloc_index.ok_or_else(|| {
                    format!(
                        "cabi_realloc required for WIT export `{}` but not exported",
                        exp.wit_name
                    )
                })?;
                opts.push(CanonOpt::Realloc(realloc_index));
            }
            if exp.needs_utf8 {
                opts.push(CanonOpt::StringUtf8);
            }
            let comp_function_index = comp.push_canonical(CanonicalDef::Lift {
                core_func_idx: core_function_index,
                opts,
                type_idx: function_type_index,
            });
            comp.push_export(ComponentExportDef {
                name: ExternName::kebab(exp.wit_name.clone()),
                sort: ComponentSort::Func,
                idx: comp_function_index,
                ty: None,
            });
        }
    }

    let wit_text = render_wit_document(package_name, has_run_export, wit_exports);
    comp.push_custom("wit-world", wit_text.as_bytes().to_vec());

    Ok(EmittedComponentOutput {
        component_bytes: comp.encode(),
        wit_text: wit_text.into(),
    })
}

fn uses_list_u8(value_type: &WitType) -> bool {
    match value_type {
        WitType::ListU8 => true,
        WitType::Record { fields, .. } => fields.iter().any(|f| uses_list_u8(&f.ty)),
        WitType::Bool
        | WitType::S8
        | WitType::U8
        | WitType::S16
        | WitType::U16
        | WitType::S32
        | WitType::U32
        | WitType::S64
        | WitType::U64
        | WitType::F32
        | WitType::F64
        | WitType::Char
        | WitType::String => false,
    }
}

fn record_deps_satisfied(
    value_type: &WitType,
    defined: &FlatMap<std::sync::Arc<str>, u32>,
) -> bool {
    match value_type {
        WitType::Record { name, fields } => {
            defined.contains_key(name)
                && fields.iter().all(|f| record_deps_satisfied(&f.ty, defined))
        }
        WitType::Bool
        | WitType::S8
        | WitType::U8
        | WitType::S16
        | WitType::U16
        | WitType::S32
        | WitType::U32
        | WitType::S64
        | WitType::U64
        | WitType::F32
        | WitType::F64
        | WitType::Char
        | WitType::String
        | WitType::ListU8 => true,
    }
}

fn build_shim_core_module(signatures: &[FuncType]) -> Vec<u8> {
    let k = signatures.len() as u64;
    let mut types = Vec::<FuncType>::new();
    let mut functions = Vec::<DefinedFunction>::with_capacity(signatures.len());
    let mut exports = Vec::<Export>::with_capacity(signatures.len() + 1);

    exports.push(Export {
        name: std::sync::Arc::from("$imports"),
        kind: ExportKind::Table,
        index: 0,
    });

    for (shim_i, signature) in signatures.iter().enumerate() {
        let type_idx = crate::wasm::lower::imports_exports::intern_type_ref(&mut types, signature);
        let mut body = Vec::with_capacity(signature.params.len() + 3);
        for p_idx in 0..signature.params.len() {
            body.push(Instruction::LocalGet(p_idx as u32));
        }
        body.push(Instruction::I32Const(shim_i as i32));
        body.push(Instruction::CallIndirect {
            type_idx,
            table_idx: 0,
        });

        let function_index = functions.len() as u32;
        functions.push(DefinedFunction {
            type_idx,
            name: None,
            locals: Vec::new(),
            body,
        });
        exports.push(Export {
            name: format!("f{shim_i}").into(),
            kind: ExportKind::Func,
            index: function_index,
        });
    }

    let module = WasmModule {
        types,
        imports: Vec::new(),
        functions,
        tables: vec![TableType {
            elem_type: RefType::FuncRef,
            limits: Limits {
                min: k,
                max: Some(k),
                is_memory64: false,
                is_shared: false,
            },
        }],
        memories: Vec::new(),
        globals: Vec::new(),
        exports,
        start: None,
        elements: Vec::new(),
        data: Vec::new(),
        emit_name_section: false,
        custom_sections: Vec::new(),
    };
    module.encode()
}

fn build_fixup_core_module(signatures: &[FuncType]) -> Vec<u8> {
    let k = signatures.len() as u64;
    let mut types = Vec::<FuncType>::new();
    let mut imports = Vec::<Import>::with_capacity(signatures.len() + 1);
    let mut func_indices = Vec::<u32>::with_capacity(signatures.len());

    imports.push(Import {
        provider: Default::default(),
        module: std::sync::Arc::from("mod"),
        name: std::sync::Arc::from("$imports"),
        desc: ImportDesc::Table(TableType {
            elem_type: RefType::FuncRef,
            limits: Limits {
                min: k,
                max: Some(k),
                is_memory64: false,
                is_shared: false,
            },
        }),
    });

    let mod_name: std::sync::Arc<str> = std::sync::Arc::from("mod");
    for (shim_i, signature) in signatures.iter().enumerate() {
        let type_index =
            crate::wasm::lower::imports_exports::intern_type_ref(&mut types, signature);
        imports.push(Import {
            provider: Default::default(),
            module: std::sync::Arc::clone(&mod_name),
            name: format!("f{shim_i}").into(),
            desc: ImportDesc::Func(type_index),
        });
        func_indices.push(shim_i as u32);
    }

    let module = WasmModule {
        types,
        imports,
        functions: Vec::new(),
        tables: Vec::new(),
        memories: Vec::new(),
        globals: Vec::new(),
        exports: Vec::new(),
        start: None,
        elements: vec![ElemSegment {
            table_idx: 0,
            offset: ConstExpr::i32(0),
            func_indices,
        }],
        data: Vec::new(),
        emit_name_section: false,
        custom_sections: Vec::new(),
    };
    module.encode()
}

fn build_cabi_mem_core_module() -> Result<Vec<u8>, String> {
    let types = vec![
        // 0: (i32) -> i32
        FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I32],
        },
        // 1: (i32) -> i64
        FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I64],
        },
        // 2: (i32, i32, i32) -> ()
        FuncType {
            params: vec![ValType::I32, ValType::I32, ValType::I32],
            results: Vec::new(),
        },
    ];
    let imports = vec![Import {
        provider: Default::default(),
        module: std::sync::Arc::from("mod"),
        name: std::sync::Arc::from("memory"),
        desc: ImportDesc::Memory(MemoryType {
            limits: Limits {
                min: 0,
                max: None,
                is_memory64: false,
                is_shared: false,
            },
        }),
    }];
    let read_u8: std::sync::Arc<str> = std::sync::Arc::from("read_u8");
    let read_u32: std::sync::Arc<str> = std::sync::Arc::from("read_u32");
    let read_u64: std::sync::Arc<str> = std::sync::Arc::from("read_u64");
    let copy_bytes: std::sync::Arc<str> = std::sync::Arc::from("copy_bytes");
    let functions = vec![
        DefinedFunction {
            type_idx: 0,
            name: Some(std::sync::Arc::clone(&read_u8)),
            locals: Vec::new(),
            body: vec![
                Instruction::LocalGet(0),
                Instruction::I32Load8U(MemArg {
                    align: 0,
                    offset: 0,
                }),
            ],
        },
        DefinedFunction {
            type_idx: 0,
            name: Some(std::sync::Arc::clone(&read_u32)),
            locals: Vec::new(),
            body: vec![
                Instruction::LocalGet(0),
                Instruction::I32Load(MemArg {
                    align: 0,
                    offset: 0,
                }),
            ],
        },
        DefinedFunction {
            type_idx: 1,
            name: Some(std::sync::Arc::clone(&read_u64)),
            locals: Vec::new(),
            body: vec![
                Instruction::LocalGet(0),
                Instruction::I64Load(MemArg {
                    align: 0,
                    offset: 0,
                }),
            ],
        },
        DefinedFunction {
            type_idx: 2,
            name: Some(std::sync::Arc::clone(&copy_bytes)),
            locals: Vec::new(),
            body: vec![
                Instruction::LocalGet(0),
                Instruction::LocalGet(1),
                Instruction::LocalGet(2),
                Instruction::MemoryCopy {
                    dst_mem: 0,
                    src_mem: 0,
                },
            ],
        },
    ];
    let exports = vec![
        Export {
            name: read_u8,
            kind: ExportKind::Func,
            index: 0,
        },
        Export {
            name: read_u32,
            kind: ExportKind::Func,
            index: 1,
        },
        Export {
            name: read_u64,
            kind: ExportKind::Func,
            index: 2,
        },
        Export {
            name: copy_bytes,
            kind: ExportKind::Func,
            index: 3,
        },
    ];
    let module = WasmModule {
        types,
        imports,
        functions,
        tables: Vec::new(),
        memories: Vec::new(),
        globals: Vec::new(),
        exports,
        start: None,
        elements: Vec::new(),
        data: Vec::new(),
        emit_name_section: false,
        custom_sections: Vec::new(),
    };
    Ok(module.encode())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn internal_shim_fixup_and_cabi_mem_modules_encode_valid_wasm_headers() {
        let signatures = vec![
            FuncType {
                params: vec![ValType::I32, ValType::I32],
                results: vec![ValType::I32],
            },
            FuncType {
                params: vec![ValType::I32, ValType::I32],
                results: vec![ValType::I32],
            },
        ];
        let shim = build_shim_core_module(&signatures);
        let fixup = build_fixup_core_module(&signatures);
        let cabi_mem = build_cabi_mem_core_module().expect("cabi_mem core module");
        for bytes in [&shim, &fixup, &cabi_mem] {
            assert!(bytes.len() >= 8);
            assert_eq!(&bytes[..8], b"\0asm\x01\x00\x00\x00");
        }
    }
}
