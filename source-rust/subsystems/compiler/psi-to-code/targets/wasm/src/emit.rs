// Orchestrates top-level `.wasm` (and `wasm32_wasi_p2` component) emission from an admitted `AbstractOperationPlan` through layout, lowering, encoding, and mandatory in-process validation.

use abstract_operations::AbstractOperation;
use diagnostics::Diagnostic;
use semantic_vocabulary::{MachineId, ScalarType, StructuralTypeId};
use target::{ExecutableImageEmissionRequest, NativeTarget, TargetProfile};
use terminal_psi::BoundaryParameterKind;

use crate::wasm::codec::{
    BlockType, ConstExpr, DefinedFunction, ElemSegment, Export, ExportKind, FuncType, Instruction,
    Limits, MemArg, RefType, TableType, ValType, WasmModule,
};
use crate::wasm::lower::{
    WasmImportPlan, collect_foreign_exports, collect_provider_exports, intern_type_vec,
    lower_plan_functions,
};
use crate::wasm::memory::{
    GLOBAL_STACK_POINTER, MemoryArena, MemoryLayout, NULL_GUARD_END, WasmLayouts,
    WasmTypeLayoutKind, align_up,
};
use crate::wasm::validate::{ExpectedWasmImport, ValidationContract, validate_wasm_binary};

pub struct WasmEmitRequest<'a> {
    pub plan: &'a target_lowering::stack::StackBodyPlan<'a>,
    pub target_profile: TargetProfile,
    pub native_target: NativeTarget,
    pub entry_machine: Option<MachineId>,
    pub image_request: &'a ExecutableImageEmissionRequest,
    pub provider_exports: &'a [target::WasmProviderExport],
    pub emit_name_section: bool,
    pub product_name: Option<&'a str>,
    pub selections: &'a optimization_core::OptimizationSelections,
}

#[derive(Debug, Clone)]
pub struct WasmEmittedOutput {
    pub wasm_bytes: Vec<u8>, // Validated core `.wasm` or Component Model binary when `is_component` is true.
    pub wit_text: Option<std::sync::Arc<str>>, // Companion `.wit` document; `Some` iff `is_component` is true.
    pub is_component: bool,
    pub expected_imports: Vec<ExpectedWasmImport>, // Exact core import contract verified by the validator.
    pub exported_symbols: Vec<std::sync::Arc<str>>,
    pub memory_layout: MemoryLayout,
    pub is_memory64: bool,
}

/// Emits and structurally validates a complete `.wasm` module for `wasm32` / `wasm64` targets.
/// Only the driver can assemble executable input from a screened artifact
/// and its admitted realization. A caller-supplied plan is not evidence.
pub(crate) fn emit_wasm_module(
    request: WasmEmitRequest<'_>,
) -> Result<WasmEmittedOutput, Vec<Diagnostic>> {
    if request
        .plan
        .functions
        .iter()
        .any(abstract_operations::AbstractFunction::has_secret_values)
        || request.plan.operations().any(|operation| {
            matches!(
                operation,
                AbstractOperation::ScalarSelect { .. }
                    | AbstractOperation::ScalarClassify { .. }
                    | AbstractOperation::ScalarDeclassify { .. }
            )
        })
    {
        return Err(vec![Diagnostic::error(
            "WebAssembly target lacks an admitted data-independent timing (DIT/DOIT) hardware model for secret data",
        )]);
    }
    let target = &request.native_target;
    let is_memory64 = target.pointer_size == 8;
    let is_shared = plan_uses_shared_memory(request.plan);

    let layouts = WasmLayouts::build(&request.plan.structural_types, target);
    let mut arena = MemoryArena::new(is_memory64, is_shared, None);
    let mut types: Vec<FuncType> = Vec::new();

    // 1. Collect explicitly admitted Wasm imports (zero ambient imports).
    let import_plan = WasmImportPlan::build(request.plan, target, &mut types)?;

    // Pre-intern all byte-sequence literals and constant aggregate tables upfront so
    // `stack_limit` is exact before function lowering.
    let static_constants = crate::wasm::lower::const_data::pre_intern_module_static_constants(
        request.plan,
        &layouts,
        &mut arena,
    );
    let layout = arena.finalize_layout();

    // 2. Lower all AbstractFunctions.
    let (mut functions, fn_metas, table_entries) = lower_plan_functions(
        request.plan,
        &import_plan,
        &layouts,
        &static_constants,
        &mut arena,
        layout.stack_limit,
        &mut types,
        request.selections,
    )?;
    verify_wasm_shadow_stack_wcsu(request.plan, &fn_metas)?;

    let imported_count = import_plan.imports.len() as u32;
    let foreign_exports = collect_foreign_exports(request.image_request);
    let provider_exports = collect_provider_exports(request.provider_exports)?;
    let mut all_exports = Vec::with_capacity(foreign_exports.len() + provider_exports.len());
    let mut exports = Vec::with_capacity(foreign_exports.len() + provider_exports.len() + 3);
    let mut exported_names = crate::wasm::id_table::FlatSet::new();
    let mut exported_symbols =
        Vec::with_capacity(foreign_exports.len() + provider_exports.len() + 2);

    exports.push(Export {
        name: std::sync::Arc::from("memory"),
        kind: ExportKind::Memory,
        index: 0,
    });
    exported_names.insert("memory".to_string());

    // 3. Emit foreign (`ForeignExport::WasmExport`) and `Build::export_provider` exports.
    let is_component_target = request.target_profile == TargetProfile::Wasm32WasiP2;
    let export_entries = foreign_exports
        .into_iter()
        .map(|spec| (spec, false))
        .chain(provider_exports.into_iter().map(|spec| (spec, true)));
    for (spec, require_lowered_body) in export_entries {
        let Some(meta) = fn_metas.get(&spec.machine_id) else {
            if require_lowered_body {
                return Err(vec![Diagnostic::error(format!(
                    "WebAssembly provider export `{}` has no lowered function body",
                    spec.export_name
                ))]);
            }
            continue;
        };
        if !exported_names.insert(spec.export_name.to_string()) {
            return Err(vec![Diagnostic::error(format!(
                "duplicate WebAssembly export name `{}`",
                spec.export_name
            ))]);
        }
        if let Some(abstract_function) = request
            .plan
            .functions
            .iter()
            .find(|abstract_function| abstract_function.machine == spec.machine_id)
        {
            let has_unsized_param = abstract_function.parameters.iter().any(|parameter| {
                parameter.scalar_type == semantic_vocabulary::ScalarType::UnsizedBoolean
            });
            let has_unsized_result = abstract_function.result.scalar().is_some_and(|result| {
                result.scalar_type == semantic_vocabulary::ScalarType::UnsizedBoolean
            });
            if has_unsized_param || has_unsized_result {
                return Err(vec![Diagnostic::error(format!(
                    "WebAssembly export `{}` uses unsized `bool` across a foreign ABI boundary; use a sized Boolean such as `bool8`",
                    spec.export_name
                ))]);
            }
        }
        let exported_function_index = request
            .plan
            .functions
            .iter()
            .find(|abstract_function| abstract_function.machine == spec.machine_id)
            .map_or(meta.wasm_func_idx, |abstract_function| {
                let declared_parameter_order = request
                    .plan
                    .abi()
                    .function(spec.machine_id)
                    .map(|(order, _)| order);
                resolve_foreign_export_function_index(
                    ForeignExportAdapterRequest {
                        export_name: &spec.export_name,
                        declared_parameter_order,
                        target_meta: meta,
                        scalar_parameter_count: abstract_function.parameters.len(),
                        structural_parameter_count: abstract_function.structural_parameters.len(),
                        is_memory64,
                        imported_function_count: imported_count,
                    },
                    &mut types,
                    &mut functions,
                )
            });
        exports.push(Export {
            name: spec.export_name.clone(),
            kind: ExportKind::Func,
            index: exported_function_index,
        });
        exported_symbols.push(spec.export_name.clone());
        all_exports.push(spec);
    }

    // 4. Synthesize Wasm entry wrapper (`wasi:cli/run@0.2.0#run` for component model,
    // or `_start` for core WASI / standalone Wasm) when ProgramEntry is present.
    let is_foreign_shared_library = matches!(
        request.image_request,
        target::ExecutableImageEmissionRequest::ForeignSharedLibrary(_)
    );
    let entry_machine = if is_foreign_shared_library {
        None
    } else {
        request.entry_machine.or(Some(request.plan.entry))
    };

    let mut has_run_export = false;
    if let Some(entry_mid) = entry_machine
        && let Some(entry_meta) = fn_metas.get(&entry_mid)
    {
        let entry_fn = request
            .plan
            .functions
            .iter()
            .find(|func| func.machine == entry_mid);
        let entry_scalar_count = entry_fn.map_or(0, |function| function.parameters.len());
        let entry_struct_types: Vec<StructuralTypeId> = entry_fn
            .map(|function| {
                function
                    .structural_parameters
                    .iter()
                    .map(|sp| sp.structural_type)
                    .collect()
            })
            .unwrap_or_default();
        if is_component_target {
            let run_type_index = intern_type_vec(
                &mut types,
                FuncType {
                    params: Vec::new(),
                    results: vec![ValType::I32],
                },
            );
            let mut locals = Vec::new();
            let mut body = Vec::new();
            emit_materialized_entry_call(
                entry_scalar_count,
                &entry_struct_types,
                entry_meta,
                &layouts,
                is_memory64,
                &mut locals,
                &mut body,
            )?;
            emit_component_run_epilogue(entry_meta.sig.results.first().copied(), &mut body);

            let run_function_index = imported_count + functions.len() as u32;
            let run_name: std::sync::Arc<str> = std::sync::Arc::from("wasi:cli/run@0.2.0#run");
            functions.push(DefinedFunction {
                type_idx: run_type_index,
                name: Some(std::sync::Arc::clone(&run_name)),
                locals,
                body,
            });
            if !exported_names.insert("wasi:cli/run@0.2.0#run".to_string()) {
                return Err(vec![Diagnostic::error(
                    "duplicate WebAssembly export name `wasi:cli/run@0.2.0#run`",
                )]);
            }
            exports.push(Export {
                name: std::sync::Arc::clone(&run_name),
                kind: ExportKind::Func,
                index: run_function_index,
            });
            exported_symbols.push(run_name);
            has_run_export = true;
        } else {
            let start_type_index = intern_type_vec(
                &mut types,
                FuncType {
                    params: Vec::new(),
                    results: Vec::new(),
                },
            );
            let mut locals = Vec::new();
            let mut body = Vec::new();
            emit_materialized_entry_call(
                entry_scalar_count,
                &entry_struct_types,
                entry_meta,
                &layouts,
                is_memory64,
                &mut locals,
                &mut body,
            )?;
            emit_core_start_epilogue(
                entry_meta.sig.results.first().copied(),
                import_plan.proc_exit_func(),
                &mut body,
            );
            let start_function_index = imported_count + functions.len() as u32;
            let start_name: std::sync::Arc<str> = std::sync::Arc::from("_start");
            functions.push(DefinedFunction {
                type_idx: start_type_index,
                name: Some(std::sync::Arc::clone(&start_name)),
                locals,
                body,
            });
            if !exported_names.insert("_start".to_string()) {
                return Err(vec![Diagnostic::error(
                    "duplicate WebAssembly export name `_start`",
                )]);
            }
            exports.push(Export {
                name: std::sync::Arc::clone(&start_name),
                kind: ExportKind::Func,
                index: start_function_index,
            });
            exported_symbols.push(start_name);
        }
    }

    // 4b. For Wasm32WasiP2 Component Model: synthesize `cabi_realloc` and Canonical ABI WIT adapters.
    let wit_exports = if is_component_target {
        let cabi_type_idx = intern_type_vec(
            &mut types,
            crate::wasm::component::cabi_realloc::cabi_realloc_func_type(),
        );
        let cabi_fn =
            crate::wasm::component::cabi_realloc::build_cabi_realloc_function(cabi_type_idx);
        let cabi_function_index = imported_count + functions.len() as u32;
        functions.push(cabi_fn);
        if !exported_names.insert("cabi_realloc".to_string()) {
            return Err(vec![Diagnostic::error(
                "duplicate WebAssembly export name `cabi_realloc`",
            )]);
        }
        let cabi_name: std::sync::Arc<str> = std::sync::Arc::from("cabi_realloc");
        exports.push(Export {
            name: std::sync::Arc::clone(&cabi_name),
            kind: ExportKind::Func,
            index: cabi_function_index,
        });
        exported_symbols.push(cabi_name);
        crate::wasm::component::wit::prepare_wit_exports(
            &all_exports,
            request.plan,
            &layouts,
            &fn_metas,
            imported_count,
            cabi_function_index,
            layout.stack_limit,
            is_memory64,
            &mut types,
            &mut functions,
            &mut exports,
            &mut exported_names,
        )?
    } else {
        Vec::new()
    };

    // 5. Build indirect call table 0 (slot 0 reserved null, 1..=table_entries.len() populated).
    let mut tables = Vec::new();
    let mut elements = Vec::new();
    if !table_entries.is_empty() {
        let len = (table_entries.len() + 1) as u64;
        tables.push(TableType {
            elem_type: RefType::FuncRef,
            limits: Limits {
                min: len,
                max: Some(len),
                is_memory64: false,
                is_shared: false,
            },
        });
        elements.push(ElemSegment {
            table_idx: 0,
            offset: ConstExpr::i32(1),
            func_indices: table_entries,
        });
    }

    let final_layout = arena.finalize_layout();
    debug_assert_eq!(
        final_layout.stack_limit, layout.stack_limit,
        "static constant interning must finish before finalize_layout()"
    );
    let start_function_index = if is_shared {
        let init_type_idx = intern_type_vec(
            &mut types,
            FuncType {
                params: Vec::new(),
                results: Vec::new(),
            },
        );
        let flag_address = arena.shared_init_flag_addr(&final_layout);
        let passive_targets = arena.passive_segment_targets();
        let init_body = crate::wasm::atomics::build_shared_memory_init_body(
            flag_address,
            &passive_targets,
            is_memory64,
            0,
        );
        let function_index = (import_plan.imports.len() + functions.len()) as u32;
        functions.push(crate::wasm::codec::module::DefinedFunction {
            type_idx: init_type_idx,
            name: Some(std::sync::Arc::from("__wasm_init_memory")),
            locals: vec![ValType::I32],
            body: init_body,
        });
        Some(function_index)
    } else {
        None
    };

    for function in &mut functions {
        if let Some(signature) = types.get(function.type_idx as usize) {
            let param_count = signature.params.len();
            let local_count = param_count + function.locals.len();
            super::peephole::compact_body(&mut function.body, local_count);
            super::peephole::optimize_function_locals(
                &mut function.body,
                param_count,
                &mut function.locals,
            );
        }
    }

    let wasm_module = WasmModule {
        types,
        imports: import_plan.imports,
        functions,
        tables,
        memories: vec![arena.memory_type(&final_layout)],
        globals: arena.globals(&final_layout),
        exports,
        start: start_function_index,
        elements,
        data: arena.data_segments(),
        emit_name_section: request.emit_name_section,
        custom_sections: Vec::new(),
    };

    let wasm_bytes = wasm_module.encode();

    // 6. Run mandatory in-process structural binary validator before returning!
    let contract = ValidationContract {
        expect_memory64: is_memory64,
        expected_imports: import_plan.expected_imports.clone(),
    };
    validate_wasm_binary(&wasm_bytes, &contract).map_err(|error| {
        vec![Diagnostic::error(format!(
            "internal wasm validator rejected emitted module: {error}"
        ))]
    })?;

    if is_component_target {
        let package_name = request.product_name.unwrap_or("omega-component");
        let component_out = crate::wasm::component::emit_component_and_wit(
            &wasm_bytes,
            &wasm_module.imports,
            &wasm_module.types,
            package_name,
            has_run_export,
            &wit_exports,
            true,
        )
        .map_err(|error| {
            vec![Diagnostic::error(format!(
                "wasm component emission failed: {error}"
            ))]
        })?;

        let mut allowed_component_imports: Vec<std::sync::Arc<str>> =
            crate::wasm::component::wasi_p2::collect_required_interfaces(&wasm_module.imports)
                .into_iter()
                .map(|iface| std::sync::Arc::from(iface.interface_name()))
                .collect();
        for imp in &wasm_module.imports {
            if imp.module.as_ref() != crate::wasm::component::OMEGA_CABI_MEM_MODULE
                && imp.provider.interface.is_none()
            {
                allowed_component_imports.push(
                    crate::wasm::component::wit::to_kebab_ident(&imp.module, "custom").into(),
                );
            }
        }
        if allowed_component_imports.len() > 1 {
            if !allowed_component_imports.is_sorted() {
                allowed_component_imports.sort_unstable();
            }
            allowed_component_imports.dedup();
        }
        let comp_contract = crate::wasm::validate::ComponentValidationContract {
            expect_memory64: is_memory64,
            expected_core_imports: import_plan.expected_imports.clone(),
            allowed_component_imports,
            require_exact_component_imports: true,
        };
        crate::wasm::validate::validate_wasm_component_binary(
            &component_out.component_bytes,
            &comp_contract,
        )
        .map_err(|error| {
            vec![Diagnostic::error(format!(
                "internal wasm component validator rejected emitted component: {error}"
            ))]
        })?;

        return Ok(WasmEmittedOutput {
            wasm_bytes: component_out.component_bytes,
            wit_text: Some(component_out.wit_text),
            is_component: true,
            expected_imports: import_plan.expected_imports,
            exported_symbols,
            memory_layout: final_layout,
            is_memory64,
        });
    }

    Ok(WasmEmittedOutput {
        wasm_bytes,
        wit_text: None,
        is_component: false,
        expected_imports: import_plan.expected_imports,
        exported_symbols,
        memory_layout: final_layout,
        is_memory64,
    })
}

fn plan_uses_shared_memory(plan: &target_lowering::stack::StackBodyPlan<'_>) -> bool {
    let uses_atomic_builtin = plan.abi().builtins().iter().any(|(_, builtin)| {
        matches!(
            builtin,
            target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait32
                | target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait64
                | target_vocabulary::CompilerBuiltinExecution::WasmAtomicNotify
        )
    });
    if uses_atomic_builtin {
        return true;
    }
    plan.functions.iter().any(|func| {
        func.blocks.iter().any(|blk| {
            blk.operations
                .iter()
                .any(|operation| matches!(operation, AbstractOperation::AtomicEvent { .. }))
        })
    })
}

/// Verifies at compile time that worst-case static shadow-stack usage across the
/// Wasm call graph does not exceed `WASM_SHADOW_STACK_RESERVE_BYTES`
/// (`wiki/spec/build/entry_roots.md`).
fn verify_wasm_shadow_stack_wcsu(
    plan: &target_lowering::stack::StackBodyPlan<'_>,
    fn_metas: &crate::wasm::id_table::FlatIdMap<
        MachineId,
        crate::wasm::lower::CompiledFunctionMeta,
    >,
) -> Result<(), Vec<Diagnostic>> {
    use crate::wasm::id_table::FlatIdMap;
    use abstract_operations::AbstractCallTarget;
    use target::WASM_SHADOW_STACK_RESERVE_BYTES;

    let mut callees_by_machine: FlatIdMap<MachineId, Vec<MachineId>> = FlatIdMap::new();
    for func in &plan.functions {
        let mut callees = Vec::new();
        for block in &func.blocks {
            for operation in &block.operations {
                if let AbstractOperation::CallStructural {
                    callee: AbstractCallTarget::Machine(callee),
                    ..
                } = operation
                {
                    callees.push(*callee);
                }
            }
        }
        callees.sort_unstable();
        callees.dedup();
        callees_by_machine.insert(func.machine, callees);
    }

    // 0 = unvisited, 1 = visiting (on active stack), 2 = finished.
    let mut visit_state: FlatIdMap<MachineId, u8> = FlatIdMap::new();
    let mut best_wcsu: FlatIdMap<MachineId, u64> = FlatIdMap::new();

    fn compute_wcsu(
        machine: MachineId,
        fn_metas: &FlatIdMap<MachineId, crate::wasm::lower::CompiledFunctionMeta>,
        callees_by_machine: &FlatIdMap<MachineId, Vec<MachineId>>,
        visit_state: &mut FlatIdMap<MachineId, u8>,
        best_wcsu: &mut FlatIdMap<MachineId, u64>,
    ) -> Result<u64, Diagnostic> {
        if let Some(&done) = best_wcsu.get(&machine) {
            return Ok(done);
        }
        let frame_bytes = fn_metas
            .get(&machine)
            .map_or(0, |meta| meta.shadow_stack_frame_bytes);
        if visit_state.get(&machine).copied() == Some(1) {
            if frame_bytes > 0 {
                return Err(Diagnostic::error(format!(
                    "WebAssembly shadow-stack demand has unbounded recursion through machine {}",
                    machine.get()
                )));
            }
            return Ok(0);
        }
        visit_state.insert(machine, 1);
        let mut max_child = 0u64;
        if let Some(callees) = callees_by_machine.get(&machine) {
            for &callee in callees {
                let child =
                    compute_wcsu(callee, fn_metas, callees_by_machine, visit_state, best_wcsu)?;
                if child > max_child {
                    max_child = child;
                }
            }
        }
        visit_state.insert(machine, 2);
        let total = frame_bytes.checked_add(max_child).ok_or_else(|| {
            Diagnostic::error("WebAssembly shadow-stack demand overflows 64-bit byte count")
        })?;
        best_wcsu.insert(machine, total);
        Ok(total)
    }

    for func in &plan.functions {
        let wcsu = compute_wcsu(
            func.machine,
            fn_metas,
            &callees_by_machine,
            &mut visit_state,
            &mut best_wcsu,
        )
        .map_err(|diagnostic| vec![diagnostic])?;
        if wcsu > WASM_SHADOW_STACK_RESERVE_BYTES {
            return Err(vec![Diagnostic::error(format!(
                "WebAssembly shadow-stack demand ({wcsu} bytes) exceeds reserve ({WASM_SHADOW_STACK_RESERVE_BYTES} bytes)"
            ))]);
        }
    }
    Ok(())
}

fn emit_materialized_entry_call(
    scalar_count: usize,
    struct_types: &[StructuralTypeId],
    entry_meta: &crate::wasm::lower::CompiledFunctionMeta,
    layouts: &WasmLayouts,
    is_memory64: bool,
    locals: &mut Vec<ValType>,
    body: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let addr_ty = if is_memory64 {
        ValType::I64
    } else {
        ValType::I32
    };

    struct MaterializedSlot {
        offset: u64,
        init_extent_base: bool,
    }

    let trailing_param_count = entry_meta
        .sig
        .params
        .len()
        .saturating_sub(scalar_count + struct_types.len());
    let mut slots: Vec<MaterializedSlot> =
        Vec::with_capacity(struct_types.len() + trailing_param_count);
    let mut cursor = 0u64;
    for &structural_type in struct_types {
        let layout = layouts.get(structural_type);
        let align = layout.map_or(8, |entry| entry.align).max(8);
        let size = align_up(layout.map_or(16, |entry| entry.size).max(8), 8);
        cursor = align_up(cursor, align);
        let init_extent_base = layout.is_some_and(|entry| match &entry.kind {
            WasmTypeLayoutKind::Record { fields } => {
                let first_is_addr = fields.first().is_some_and(|field| match &field.field_type {
                    terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(it)) => {
                        it.is_address()
                    }
                    terminal_psi::StructuralFieldType::RefinedScalar(refined) => {
                        matches!(refined.carrier(), ScalarType::Integer(it) if it.is_address())
                    }
                    terminal_psi::StructuralFieldType::Scalar(_)
                    | terminal_psi::StructuralFieldType::Atomic(_)
                    | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                    | terminal_psi::StructuralFieldType::BoundedInteger(_)
                    | terminal_psi::StructuralFieldType::IeeeFloat(_)
                    | terminal_psi::StructuralFieldType::ByteSequence(_)
                    | terminal_psi::StructuralFieldType::PredicateByteSequence { .. }
                    | terminal_psi::StructuralFieldType::Structural(_)
                    | terminal_psi::StructuralFieldType::Erased { .. } => false,
                });
                fields.len() == 2
                    && fields[0].offset == 0
                    && first_is_addr
                    && fields[1].offset == 8
                    && fields[1].size == 8
            }
            WasmTypeLayoutKind::Empty
            | WasmTypeLayoutKind::Scalar(_)
            | WasmTypeLayoutKind::PointerSized
            | WasmTypeLayoutKind::FatDescriptor
            | WasmTypeLayoutKind::Reference(_)
            | WasmTypeLayoutKind::FixedBytes { .. }
            | WasmTypeLayoutKind::Sum { .. } => false,
        });
        slots.push(MaterializedSlot {
            offset: cursor,
            init_extent_base,
        });
        cursor += size;
    }

    // Reserve any trailing non-scalar ABI parameters (e.g. `sret` output buffer).
    let covered_params = scalar_count + struct_types.len();
    for param_ty in entry_meta.sig.params.iter().skip(covered_params) {
        if *param_ty == addr_ty {
            cursor = align_up(cursor, 8);
            let size = align_up(entry_meta.sret_size.unwrap_or(16).max(8), 8);
            slots.push(MaterializedSlot {
                offset: cursor,
                init_extent_base: false,
            });
            cursor += size;
        }
    }

    let frame_bytes = align_up(cursor, 16);
    let frame_local = if frame_bytes > 0 {
        let local_index = locals.len() as u32;
        locals.push(addr_ty);
        body.push(Instruction::GlobalGet(GLOBAL_STACK_POINTER));
        if is_memory64 {
            body.push(Instruction::I64Const(frame_bytes as i64));
            body.push(Instruction::I64Sub);
        } else {
            body.push(Instruction::I32Const(frame_bytes as i32));
            body.push(Instruction::I32Sub);
        }
        body.push(Instruction::LocalTee(local_index));
        body.push(Instruction::GlobalSet(GLOBAL_STACK_POINTER));

        // Zero the entire materialized frame in one `memory.fill` pass (4 ops
        // instead of `3 * (total_slot_bytes / 8)` scalar stores), then seed any
        // `Extent` slot base pointers with `NULL_GUARD_END` (`0x0400`).
        body.push(Instruction::LocalGet(local_index));
        body.push(Instruction::I32Const(0));
        if is_memory64 {
            body.push(Instruction::I64Const(frame_bytes as i64));
        } else {
            body.push(Instruction::I32Const(frame_bytes as i32));
        }
        body.push(Instruction::MemoryFill(0));

        for slot in &slots {
            // Entry `Extent` parameters carry `(base: addr, len: u64)` and require a non-null
            // base pointer even when empty; we seed `base = NULL_GUARD_END` (`0x0400`).
            if slot.init_extent_base {
                body.push(Instruction::LocalGet(local_index));
                if is_memory64 {
                    body.push(Instruction::I64Const(NULL_GUARD_END as i64));
                    body.push(Instruction::I64Store(MemArg::new(8, slot.offset)));
                } else {
                    body.push(Instruction::I32Const(NULL_GUARD_END as i32));
                    body.push(Instruction::I32Store(MemArg::new(4, slot.offset)));
                }
            }
        }
        Some(local_index)
    } else {
        None
    };

    for (param_idx, param_ty) in entry_meta.sig.params.iter().enumerate() {
        if param_idx < scalar_count {
            body.push(zero_value_instruction(*param_ty)?);
        } else if let Some(frame_idx) = frame_local
            && let Some(slot) = slots.get(param_idx - scalar_count)
        {
            body.push(Instruction::LocalGet(frame_idx));
            if slot.offset > 0 {
                if is_memory64 {
                    body.push(Instruction::I64Const(slot.offset as i64));
                    body.push(Instruction::I64Add);
                } else {
                    body.push(Instruction::I32Const(slot.offset as i32));
                    body.push(Instruction::I32Add);
                }
            }
        } else {
            body.push(zero_value_instruction(*param_ty)?);
        }
    }

    body.push(Instruction::Call(entry_meta.wasm_func_idx));

    if let Some(frame_idx) = frame_local {
        body.push(Instruction::LocalGet(frame_idx));
        if is_memory64 {
            body.push(Instruction::I64Const(frame_bytes as i64));
            body.push(Instruction::I64Add);
        } else {
            body.push(Instruction::I32Const(frame_bytes as i32));
            body.push(Instruction::I32Add);
        }
        body.push(Instruction::GlobalSet(GLOBAL_STACK_POINTER));
    }
    Ok(())
}

fn emit_component_run_epilogue(result_vt: Option<ValType>, body: &mut Vec<Instruction>) {
    if let Some(ret_vt) = result_vt {
        match ret_vt {
            ValType::I32 => {
                body.push(Instruction::I32Const(0));
                body.push(Instruction::I32Ne);
            }
            ValType::I64 => {
                body.push(Instruction::I64Const(0));
                body.push(Instruction::I64Ne);
            }
            ValType::F32 | ValType::F64 | ValType::V128 | ValType::FuncRef | ValType::ExternRef => {
                body.push(Instruction::Drop);
                body.push(Instruction::I32Const(0));
            }
        }
    } else {
        body.push(Instruction::I32Const(0));
    }
}

fn emit_core_start_epilogue(
    result_vt: Option<ValType>,
    proc_exit_func: Option<u32>,
    body: &mut Vec<Instruction>,
) {
    if let Some(ret_vt) = result_vt {
        if let Some(proc_exit_idx) = proc_exit_func {
            match ret_vt {
                ValType::I32 => {
                    body.push(Instruction::Call(proc_exit_idx));
                }
                ValType::I64 => {
                    body.push(Instruction::I32WrapI64);
                    body.push(Instruction::Call(proc_exit_idx));
                }
                ValType::F32
                | ValType::F64
                | ValType::V128
                | ValType::FuncRef
                | ValType::ExternRef => {
                    body.push(Instruction::Drop);
                }
            }
        } else {
            match ret_vt {
                ValType::I32 => {
                    body.push(Instruction::If(BlockType::Empty));
                    body.push(Instruction::Unreachable);
                    body.push(Instruction::End);
                }
                ValType::I64 => {
                    body.push(Instruction::I64Const(0));
                    body.push(Instruction::I64Ne);
                    body.push(Instruction::If(BlockType::Empty));
                    body.push(Instruction::Unreachable);
                    body.push(Instruction::End);
                }
                ValType::F32
                | ValType::F64
                | ValType::V128
                | ValType::FuncRef
                | ValType::ExternRef => body.push(Instruction::Drop),
            }
        }
    }
}

fn zero_value_instruction(param_ty: ValType) -> Result<Instruction, Vec<Diagnostic>> {
    match param_ty {
        ValType::I32 => Ok(Instruction::I32Const(0)),
        ValType::I64 => Ok(Instruction::I64Const(0)),
        ValType::F32 => Ok(Instruction::F32Const(0)),
        ValType::F64 => Ok(Instruction::F64Const(0)),
        ValType::V128 => Ok(crate::wasm::simd::v128_const([0u8; 16])),
        ValType::FuncRef | ValType::ExternRef => Err(vec![Diagnostic::error(format!(
            "WebAssembly entry wrapper cannot synthesize default value for reference parameter type {param_ty:?}"
        ))]),
    }
}

fn parameter_order_requires_export_adapter(
    parameter_order: &[BoundaryParameterKind],
    scalar_parameter_count: usize,
    structural_parameter_count: usize,
) -> bool {
    let mut counted_scalars = 0usize;
    let mut counted_structurals = 0usize;
    let mut seen_structural = false;
    let mut has_scalar_after_structural = false;

    for parameter_kind in parameter_order {
        match parameter_kind {
            BoundaryParameterKind::Scalar => {
                counted_scalars += 1;
                if seen_structural {
                    has_scalar_after_structural = true;
                }
            }
            BoundaryParameterKind::Structural => {
                counted_structurals += 1;
                seen_structural = true;
            }
        }
    }

    counted_scalars == scalar_parameter_count
        && counted_structurals == structural_parameter_count
        && has_scalar_after_structural
}

struct ForeignExportAdapterRequest<'a> {
    export_name: &'a str,
    declared_parameter_order: Option<&'a [BoundaryParameterKind]>,
    target_meta: &'a crate::wasm::lower::CompiledFunctionMeta,
    scalar_parameter_count: usize,
    structural_parameter_count: usize,
    is_memory64: bool,
    imported_function_count: u32,
}

fn resolve_foreign_export_function_index(
    request: ForeignExportAdapterRequest<'_>,
    types: &mut Vec<FuncType>,
    functions: &mut Vec<DefinedFunction>,
) -> u32 {
    let ForeignExportAdapterRequest {
        export_name,
        declared_parameter_order,
        target_meta,
        scalar_parameter_count,
        structural_parameter_count,
        is_memory64,
        imported_function_count,
    } = request;
    let Some(parameter_order) = declared_parameter_order else {
        return target_meta.wasm_func_idx;
    };
    if !parameter_order_requires_export_adapter(
        parameter_order,
        scalar_parameter_count,
        structural_parameter_count,
    ) {
        return target_meta.wasm_func_idx;
    }

    let address_val_type = if is_memory64 {
        ValType::I64
    } else {
        ValType::I32
    };
    let has_sret_parameter = target_meta.sret_size.is_some();
    let expected_internal_param_count =
        scalar_parameter_count + structural_parameter_count + usize::from(has_sret_parameter);
    if target_meta.sig.params.len() != expected_internal_param_count {
        return target_meta.wasm_func_idx;
    }

    let mut wrapper_parameters = Vec::with_capacity(expected_internal_param_count);
    let mut scalar_wrapper_indices = Vec::with_capacity(scalar_parameter_count);
    let mut structural_wrapper_indices = Vec::with_capacity(structural_parameter_count);
    let mut scalar_cursor = 0usize;

    for (wrapper_param_position, parameter_kind) in parameter_order.iter().enumerate() {
        let wrapper_local_index = wrapper_param_position as u32;
        match parameter_kind {
            BoundaryParameterKind::Scalar => {
                wrapper_parameters.push(target_meta.sig.params[scalar_cursor]);
                scalar_wrapper_indices.push(wrapper_local_index);
                scalar_cursor += 1;
            }
            BoundaryParameterKind::Structural => {
                wrapper_parameters.push(address_val_type);
                structural_wrapper_indices.push(wrapper_local_index);
            }
        }
    }

    let sret_wrapper_index = if has_sret_parameter {
        let index = wrapper_parameters.len() as u32;
        wrapper_parameters.push(address_val_type);
        Some(index)
    } else {
        None
    };

    let wrapper_signature = FuncType {
        params: wrapper_parameters,
        results: target_meta.sig.results.clone(),
    };
    let wrapper_type_index = intern_type_vec(types, wrapper_signature);

    let mut body = Vec::with_capacity(expected_internal_param_count + 1);
    for local_index in scalar_wrapper_indices {
        body.push(Instruction::LocalGet(local_index));
    }
    for local_index in structural_wrapper_indices {
        body.push(Instruction::LocalGet(local_index));
    }
    if let Some(sret_local_index) = sret_wrapper_index {
        body.push(Instruction::LocalGet(sret_local_index));
    }
    body.push(Instruction::Call(target_meta.wasm_func_idx));

    let wrapper_function_index = imported_function_count + functions.len() as u32;
    functions.push(DefinedFunction {
        type_idx: wrapper_type_index,
        name: Some(format!("{export_name}$export_order_adapter").into()),
        locals: Vec::new(),
        body,
    });
    wrapper_function_index
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::lower::CompiledFunctionMeta;
    use crate::wasm::memory::{WasmFieldLayout, WasmTypeLayout};
    use semantic_vocabulary::{IntegerSign, IntegerType, StructuralFieldId};
    use target::NativeTarget;
    use terminal_psi::StructuralFieldType;

    #[test]
    fn entry_wrapper_materializes_non_null_extents_for_wasm32_and_wasm64() {
        let extent_type = StructuralTypeId::new(1).expect("valid id");
        let f0 = StructuralFieldId::new(1).expect("valid field");
        let f1 = StructuralFieldId::new(2).expect("valid field");
        let address_int = IntegerType::address(64).expect("address int");
        let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 int");

        for (target, is_mem64) in [
            (NativeTarget::wasm32_wasi(), false),
            (NativeTarget::wasm64_wasi(), true),
        ] {
            let mut layouts = WasmLayouts::build(&[], &target);
            layouts.insert_test_layout(WasmTypeLayout {
                id: extent_type,
                size: 16,
                align: 8,
                kind: WasmTypeLayoutKind::Record {
                    fields: vec![
                        WasmFieldLayout {
                            id: f0,
                            offset: 0,
                            size: layouts.pointer_size,
                            align: layouts.pointer_align,
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                                address_int,
                            )),
                        },
                        WasmFieldLayout {
                            id: f1,
                            offset: 8,
                            size: 8,
                            align: 8,
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(u64_int)),
                        },
                    ],
                },
            });
            let address_type = if is_mem64 { ValType::I64 } else { ValType::I32 };
            let entry_meta = CompiledFunctionMeta {
                machine_id: MachineId::new(10).expect("valid machine id"),
                wasm_func_idx: 0,
                type_idx: 0,
                sig: FuncType {
                    params: vec![address_type, address_type],
                    results: Vec::new(),
                },
                sret_size: None,
                result_scalar: None,
                shadow_stack_frame_bytes: 0,
            };
            let mut locals = Vec::new();
            let mut body = Vec::new();
            emit_materialized_entry_call(
                0,
                &[extent_type, extent_type],
                &entry_meta,
                &layouts,
                is_mem64,
                &mut locals,
                &mut body,
            )
            .expect("entry wrapper should materialize Extent args");
            assert_eq!(locals, vec![address_type]);
            assert!(
                body.contains(&if is_mem64 {
                    Instruction::I64Const(NULL_GUARD_END as i64)
                } else {
                    Instruction::I32Const(NULL_GUARD_END as i32)
                }),
                "Extent.base must be initialized to NULL_GUARD_END (0x0400)"
            );
            let call_pos = body
                .iter()
                .position(|i| matches!(i, Instruction::Call(0)))
                .expect("entry call present");
            let expected_add = if is_mem64 {
                Instruction::I64Add
            } else {
                Instruction::I32Add
            };
            assert_eq!(body[call_pos - 1], expected_add);
            assert_eq!(body[call_pos - 4], Instruction::LocalGet(0));
            assert!(
                !body[..call_pos].iter().any(|ins| matches!(
                    ins,
                    Instruction::I32Const(0) | Instruction::I64Const(0)
                ) && matches!(
                    body[call_pos - 1],
                    Instruction::I32Const(0) | Instruction::I64Const(0)
                )),
                "Extent pointers passed to entry must never be 0"
            );
            assert!(
                body.contains(&Instruction::MemoryFill(0)),
                "materialized frame zeroing must use a single memory.fill pass"
            );
            assert_eq!(
                body.len(),
                24,
                "two Extent slots should emit exactly 24 instructions (5 prologue + 4 fill + 6 seeds + 4 args + 1 call + 4 epilogue)"
            );
            assert_eq!(
                body.last(),
                Some(&Instruction::GlobalSet(GLOBAL_STACK_POINTER)),
                "wrapper must restore $__stack_pointer after calling entry"
            );
        }
    }

    #[test]
    fn entry_wrapper_epilogues_match_component_and_core_start_contracts() {
        let mut comp_i32 = Vec::new();
        emit_component_run_epilogue(Some(ValType::I32), &mut comp_i32);
        assert_eq!(comp_i32, vec![Instruction::I32Const(0), Instruction::I32Ne]);

        let mut comp_f64 = Vec::new();
        emit_component_run_epilogue(Some(ValType::F64), &mut comp_f64);
        assert_eq!(comp_f64, vec![Instruction::Drop, Instruction::I32Const(0)]);

        let mut start_proc = Vec::new();
        emit_core_start_epilogue(Some(ValType::I64), Some(0), &mut start_proc);
        assert_eq!(
            start_proc,
            vec![Instruction::I32WrapI64, Instruction::Call(0)]
        );

        let mut start_trap = Vec::new();
        emit_core_start_epilogue(Some(ValType::I64), None, &mut start_trap);
        assert_eq!(
            start_trap,
            vec![
                Instruction::I64Const(0),
                Instruction::I64Ne,
                Instruction::If(BlockType::Empty),
                Instruction::Unreachable,
                Instruction::End,
            ]
        );
    }

    #[test]
    fn foreign_export_adapter_preserves_declared_parameter_order_for_mixed_params() {
        for is_memory64 in [false, true] {
            let address_val_type = if is_memory64 {
                ValType::I64
            } else {
                ValType::I32
            };
            let target_meta = CompiledFunctionMeta {
                machine_id: MachineId::new(42).expect("valid machine id"),
                wasm_func_idx: 3,
                type_idx: 0,
                sig: FuncType {
                    params: vec![
                        ValType::I32,
                        ValType::F64,
                        address_val_type,
                        address_val_type,
                        address_val_type,
                    ],
                    results: Vec::new(),
                },
                sret_size: Some(16),
                result_scalar: None,
                shadow_stack_frame_bytes: 0,
            };
            let declared_order = [
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Scalar,
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Scalar,
            ];
            let mut types = vec![target_meta.sig.clone()];
            let mut functions = vec![
                DefinedFunction {
                    type_idx: 0,
                    name: Some(std::sync::Arc::from("internal_target")),
                    locals: Vec::new(),
                    body: Vec::new(),
                };
                2
            ];

            let exported_index = resolve_foreign_export_function_index(
                ForeignExportAdapterRequest {
                    export_name: "mixed_export",
                    declared_parameter_order: Some(&declared_order),
                    target_meta: &target_meta,
                    scalar_parameter_count: 2,
                    structural_parameter_count: 2,
                    is_memory64,
                    imported_function_count: 2,
                },
                &mut types,
                &mut functions,
            );

            assert_eq!(exported_index, 4);
            let adapter = functions.last().expect("adapter emitted");
            assert_eq!(
                types[adapter.type_idx as usize],
                FuncType {
                    params: vec![
                        address_val_type,
                        ValType::I32,
                        address_val_type,
                        ValType::F64,
                        address_val_type,
                    ],
                    results: Vec::new(),
                }
            );
            assert_eq!(
                adapter.body,
                vec![
                    Instruction::LocalGet(1),
                    Instruction::LocalGet(3),
                    Instruction::LocalGet(0),
                    Instruction::LocalGet(2),
                    Instruction::LocalGet(4),
                    Instruction::Call(3),
                ]
            );
        }
    }

    #[test]
    fn foreign_export_skips_adapter_when_declared_order_matches_internal_order() {
        let target_meta = CompiledFunctionMeta {
            machine_id: MachineId::new(7).expect("valid machine id"),
            wasm_func_idx: 5,
            type_idx: 0,
            sig: FuncType {
                params: vec![ValType::I32, ValType::I32],
                results: vec![ValType::I32],
            },
            sret_size: None,
            result_scalar: None,
            shadow_stack_frame_bytes: 0,
        };
        let declared_order = [
            BoundaryParameterKind::Scalar,
            BoundaryParameterKind::Structural,
        ];
        let mut types = vec![target_meta.sig.clone()];
        let mut functions = Vec::new();

        let exported_index = resolve_foreign_export_function_index(
            ForeignExportAdapterRequest {
                export_name: "already_ordered",
                declared_parameter_order: Some(&declared_order),
                target_meta: &target_meta,
                scalar_parameter_count: 1,
                structural_parameter_count: 1,
                is_memory64: false,
                imported_function_count: 0,
            },
            &mut types,
            &mut functions,
        );

        assert_eq!(exported_index, 5);
        assert!(functions.is_empty());
    }

    #[test]
    fn start_epilogue_and_zero_value_handle_floats_v128_and_reject_refs() {
        use crate::wasm::codec::module::{Import, ImportDesc, Limits, MemoryType};
        use crate::wasm::validate::ExpectedWasmImport;

        for is_memory64 in [false, true] {
            for return_type in [ValType::F32, ValType::F64] {
                let mut module = WasmModule::default();
                module.memories.push(MemoryType {
                    limits: Limits {
                        min: 1,
                        max: None,
                        is_memory64,
                        is_shared: false,
                    },
                });
                let proc_exit_type = module.intern_type(FuncType {
                    params: vec![ValType::I32],
                    results: Vec::new(),
                });
                let entry_type = module.intern_type(FuncType {
                    params: vec![ValType::V128],
                    results: vec![return_type],
                });
                let start_type = module.intern_type(FuncType {
                    params: Vec::new(),
                    results: Vec::new(),
                });
                module.imports.push(Import {
                    provider: host_provider_inputs::wasm::WasmProvider::for_import(
                        "wasi_snapshot_preview1",
                        "proc_exit",
                    ),
                    module: std::sync::Arc::from("wasi_snapshot_preview1"),
                    name: std::sync::Arc::from("proc_exit"),
                    desc: ImportDesc::Func(proc_exit_type),
                });
                let return_const = match return_type {
                    ValType::F32 => Instruction::F32Const(0),
                    ValType::F64 => Instruction::F64Const(0),
                    ValType::I32
                    | ValType::I64
                    | ValType::V128
                    | ValType::FuncRef
                    | ValType::ExternRef => unreachable!("test loop covers F32 and F64 only"),
                };
                module.functions.push(DefinedFunction {
                    type_idx: entry_type,
                    name: Some(std::sync::Arc::from("entry")),
                    locals: Vec::new(),
                    body: vec![return_const],
                });
                let mut start_body = vec![
                    zero_value_instruction(ValType::V128)
                        .expect("V128 zero value must emit v128.const"),
                    Instruction::Call(1),
                ];
                emit_core_start_epilogue(Some(return_type), Some(0), &mut start_body);
                module.functions.push(DefinedFunction {
                    type_idx: start_type,
                    name: Some(std::sync::Arc::from("_start")),
                    locals: Vec::new(),
                    body: start_body,
                });
                module.exports.push(Export {
                    name: std::sync::Arc::from("_start"),
                    kind: ExportKind::Func,
                    index: 2,
                });
                validate_wasm_binary(
                    &module.encode(),
                    &ValidationContract {
                        expect_memory64: is_memory64,
                        expected_imports: vec![ExpectedWasmImport {
                            module: std::sync::Arc::from("wasi_snapshot_preview1"),
                            name: std::sync::Arc::from("proc_exit"),
                            params: vec![ValType::I32],
                            results: Vec::new(),
                        }],
                    },
                )
                .expect("_start with V128 arg, float return, and imported proc_exit must validate");
            }
        }

        assert_eq!(
            zero_value_instruction(ValType::V128).expect("V128 zero value"),
            crate::wasm::simd::v128_const([0u8; 16])
        );
        for reference_type in [ValType::FuncRef, ValType::ExternRef] {
            let diagnostics = zero_value_instruction(reference_type)
                .expect_err("reference parameter types must fail closed");
            assert!(
                diagnostics[0].message.contains("reference parameter type"),
                "unexpected diagnostic: {}",
                diagnostics[0].message
            );
        }
    }
}
