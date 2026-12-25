// Maps exported Omega machines to Canonical ABI WIT types, synthesizes core-to-WIT export adapter wrappers, and formats companion `.wit` documents.

use crate::wasm::id_table::{FlatMap, FlatSet};

use abstract_operations::{AbstractFunction, AbstractFunctionResult};
use semantic_vocabulary::{IntegerSign, ScalarType, StructuralTypeId};
use terminal_psi::{BoundaryParameterKind, StructuralTypeShape};

use crate::wasm::codec::{DefinedFunction, FuncType, Instruction, MemArg, ValType};
use crate::wasm::component::model::{ComponentFuncType, ComponentPrimType, ComponentValType};
use crate::wasm::lower::CompiledFunctionMeta;
use crate::wasm::lower::imports_exports::{WasmExportSpec, intern_type_vec};
use crate::wasm::lower::scalar::scalar_to_val_type;
use crate::wasm::lower::storage::{emit_shadow_stack_epilogue, emit_shadow_stack_prologue};
use crate::wasm::memory::{WasmLayouts, WasmTypeLayoutKind, align_up};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WitType {
    Bool,
    S8,
    U8,
    S16,
    U16,
    S32,
    U32,
    S64,
    U64,
    F32,
    F64,
    Char,
    String,
    ListU8,
    Record {
        name: std::sync::Arc<str>,
        fields: Vec<WitRecordField>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WitRecordField {
    pub name: std::sync::Arc<str>,
    pub ty: WitType,
    /// Byte offset inside the Omega structural layout (if mapped from a Record).
    pub omega_offset: u64,
}

impl WitType {
    /// Canonical ABI byte size and alignment in linear memory (32-bit Wasm ABI).
    pub fn cabi_size_align(&self) -> (u32, u32) {
        match self {
            Self::Bool | Self::S8 | Self::U8 => (1, 1),
            Self::S16 | Self::U16 => (2, 2),
            Self::S32 | Self::U32 | Self::F32 | Self::Char => (4, 4),
            Self::S64 | Self::U64 | Self::F64 => (8, 8),
            Self::String | Self::ListU8 => (8, 4),
            Self::Record { fields, .. } => {
                let mut offset = 0u32;
                let mut max_align = 1u32;
                for f in fields {
                    let (sz, al) = f.ty.cabi_size_align();
                    offset = align_u32(offset, al);
                    offset += sz;
                    max_align = max_align.max(al);
                }
                (align_u32(offset.max(1), max_align), max_align)
            }
        }
    }

    /// Canonical ABI flat core Wasm representation.
    pub fn push_flat_val_types(&self, out: &mut Vec<ValType>) {
        match self {
            Self::Bool
            | Self::S8
            | Self::U8
            | Self::S16
            | Self::U16
            | Self::S32
            | Self::U32
            | Self::Char => out.push(ValType::I32),
            Self::S64 | Self::U64 => out.push(ValType::I64),
            Self::F32 => out.push(ValType::F32),
            Self::F64 => out.push(ValType::F64),
            Self::String | Self::ListU8 => {
                out.push(ValType::I32);
                out.push(ValType::I32);
            }
            Self::Record { fields, .. } => {
                for f in fields {
                    f.ty.push_flat_val_types(out);
                }
            }
        }
    }

    pub fn flat_len(&self) -> usize {
        match self {
            Self::String | Self::ListU8 => 2,
            Self::Record { fields, .. } => fields.iter().map(|field| field.ty.flat_len()).sum(),
            Self::Bool
            | Self::S8
            | Self::U8
            | Self::S16
            | Self::U16
            | Self::S32
            | Self::U32
            | Self::S64
            | Self::U64
            | Self::F32
            | Self::F64
            | Self::Char => 1,
        }
    }

    pub fn contains_string(&self) -> bool {
        match self {
            Self::String => true,
            Self::Record { fields, .. } => fields.iter().any(|f| f.ty.contains_string()),
            Self::Bool
            | Self::S8
            | Self::U8
            | Self::S16
            | Self::U16
            | Self::S32
            | Self::U32
            | Self::S64
            | Self::U64
            | Self::F32
            | Self::F64
            | Self::Char
            | Self::ListU8 => false,
        }
    }

    pub fn contains_memory(&self) -> bool {
        match self {
            Self::String | Self::ListU8 => true,
            Self::Record { fields, .. } => fields.iter().any(|f| f.ty.contains_memory()),
            Self::Bool
            | Self::S8
            | Self::U8
            | Self::S16
            | Self::U16
            | Self::S32
            | Self::U32
            | Self::S64
            | Self::U64
            | Self::F32
            | Self::F64
            | Self::Char => false,
        }
    }

    pub fn wit_syntax(&self) -> std::borrow::Cow<'_, str> {
        let syntax = match self {
            Self::Bool => "bool",
            Self::S8 => "s8",
            Self::U8 => "u8",
            Self::S16 => "s16",
            Self::U16 => "u16",
            Self::S32 => "s32",
            Self::U32 => "u32",
            Self::S64 => "s64",
            Self::U64 => "u64",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::Char => "char",
            Self::String => "string",
            Self::ListU8 => "list<u8>",
            Self::Record { name, .. } => return wit_identifier(name),
        };
        std::borrow::Cow::Borrowed(syntax)
    }

    pub fn collect_records<'a>(
        &'a self,
        out: &mut FlatMap<std::sync::Arc<str>, &'a [WitRecordField]>,
    ) {
        if let Self::Record { name, fields } = self {
            for f in fields {
                f.ty.collect_records(out);
            }
            out.or_insert_with(std::sync::Arc::clone(name), || fields.as_slice());
        }
    }

    pub fn collect_records_borrowed<'a>(
        &'a self,
        out: &mut FlatMap<&'a str, &'a [WitRecordField]>,
    ) {
        if let Self::Record { name, fields } = self {
            for field in fields {
                field.ty.collect_records_borrowed(out);
            }
            out.or_insert_with(name.as_ref(), || fields.as_slice());
        }
    }
}

#[derive(Debug, Clone)]
pub struct WitParamSpec {
    pub name: std::sync::Arc<str>,
    pub ty: WitType,
    pub is_structural: bool,
    pub structural_type: Option<StructuralTypeId>,
    /// Position in `AbstractFunction::parameters` or `structural_parameters`.
    pub group_index: usize,
}

#[derive(Debug, Clone)]
pub struct WitExportSpec {
    pub raw_export_name: std::sync::Arc<str>,
    pub wit_name: std::sync::Arc<str>, // Deduplicated kebab-case WIT export identifier.
    pub core_export_name: std::sync::Arc<str>, // Either the direct core export or a synthesized `__wit_export_*` adapter.
    pub core_func_idx: u32,
    pub params: Vec<WitParamSpec>,
    pub result: Option<(WitType, bool)>, // (type, is_structural)
    pub needs_memory: bool,              // True when `canon lift` requires `CanonOpt::Memory`.
    pub needs_realloc: bool, // True when incoming params require host allocation via `cabi_realloc`.
    pub needs_utf8: bool, // True when any param or result transitively contains `WitType::String`.
}

impl WitExportSpec {
    pub fn to_component_func_type(
        &self,
        defined_type_indices: &FlatMap<std::sync::Arc<str>, u32>,
    ) -> ComponentFuncType {
        let params = self
            .params
            .iter()
            .map(|p| {
                (
                    p.name.clone(),
                    wit_to_component_val_type(&p.ty, defined_type_indices),
                )
            })
            .collect();
        let result = self
            .result
            .as_ref()
            .map(|(ty, _)| wit_to_component_val_type(ty, defined_type_indices));
        ComponentFuncType { params, result }
    }
}

pub fn wit_to_component_val_type(
    ty: &WitType,
    defined_type_indices: &FlatMap<std::sync::Arc<str>, u32>,
) -> ComponentValType {
    match ty {
        WitType::Bool => ComponentValType::Primitive(ComponentPrimType::Bool),
        WitType::S8 => ComponentValType::Primitive(ComponentPrimType::S8),
        WitType::U8 => ComponentValType::Primitive(ComponentPrimType::U8),
        WitType::S16 => ComponentValType::Primitive(ComponentPrimType::S16),
        WitType::U16 => ComponentValType::Primitive(ComponentPrimType::U16),
        WitType::S32 => ComponentValType::Primitive(ComponentPrimType::S32),
        WitType::U32 => ComponentValType::Primitive(ComponentPrimType::U32),
        WitType::S64 => ComponentValType::Primitive(ComponentPrimType::S64),
        WitType::U64 => ComponentValType::Primitive(ComponentPrimType::U64),
        WitType::F32 => ComponentValType::Primitive(ComponentPrimType::F32),
        WitType::F64 => ComponentValType::Primitive(ComponentPrimType::F64),
        WitType::Char => ComponentValType::Primitive(ComponentPrimType::Char),
        WitType::String => ComponentValType::Primitive(ComponentPrimType::String),
        WitType::ListU8 => ComponentValType::TypeIdx(
            *defined_type_indices
                .get("__list_u8")
                .expect("__list_u8 type index must be defined"),
        ),
        WitType::Record { name, .. } => ComponentValType::TypeIdx(
            *defined_type_indices
                .get(name.as_ref())
                .expect("record type index must be defined"),
        ),
    }
}

pub fn to_kebab_ident(raw: &str, fallback: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut prev_dash = true;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            if ch.is_ascii_uppercase() && !prev_dash && !out.is_empty() {
                // Insert dash before camelCase hump only if previous was lowercase.
                if out.as_bytes().last().is_some_and(u8::is_ascii_lowercase) {
                    out.push('-');
                }
            }
            out.push(ch.to_ascii_lowercase());
            prev_dash = false;
        } else if (ch == '_' || ch == '-' || ch == ':' || ch == '.')
            && !prev_dash
            && !out.is_empty()
        {
            out.push('-');
            prev_dash = true;
        }
    }
    while out.ends_with('-') {
        out.pop();
    }
    if out.is_empty() || out.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        if out.is_empty() {
            fallback.to_owned()
        } else {
            format!("{fallback}-{out}")
        }
    } else {
        out
    }
}

pub fn scalar_to_wit_type(scalar: ScalarType, is_memory64: bool) -> WitType {
    match scalar {
        ScalarType::BooleanBits(_) => WitType::Bool,
        ScalarType::IeeeFloat(fmt) => match fmt {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => WitType::F32,
            semantic_vocabulary::IeeeFloatFormat::Binary64 => WitType::F64,
        },
        ScalarType::Callable(_) => WitType::U32,
        ScalarType::Integer(int) => {
            let bits = if int.is_address() {
                if is_memory64 { 64 } else { 32 }
            } else {
                int.bits().unwrap_or(64)
            };
            let signed = int.sign() == IntegerSign::Signed;
            match (signed, bits) {
                (true, 1..=8) => WitType::S8,
                (false, 1..=8) => WitType::U8,
                (true, 9..=16) => WitType::S16,
                (false, 9..=16) => WitType::U16,
                (true, 17..=32) => WitType::S32,
                (false, 17..=32) => WitType::U32,
                (true, _) => WitType::S64,
                (false, _) => WitType::U64,
            }
        }
    }
}

pub fn structural_to_wit_type(
    struct_id: StructuralTypeId,
    module: &target_lowering::stack::StackBodyPlan<'_>,
    layouts: &WasmLayouts,
    is_memory64: bool,
    visiting: &mut Vec<StructuralTypeId>,
) -> Option<WitType> {
    if visiting.contains(&struct_id) {
        return None;
    }
    let layout = layouts.get(struct_id)?;
    let decl = module.structural_type(struct_id);
    let raw_name = decl
        .and_then(|d| module.identities.text(d.identity))
        .unwrap_or("record");

    match &layout.kind {
        WasmTypeLayoutKind::Scalar(sc) => Some(scalar_to_wit_type(*sc, is_memory64)),
        // A pointer and length alone do not establish a UTF-8 contract.
        WasmTypeLayoutKind::FatDescriptor => match &decl?.shape {
            StructuralTypeShape::ByteSequence(carrier) if carrier.is_borrowed() => {
                Some(WitType::ListU8)
            }
            StructuralTypeShape::ElementView { element, .. } => {
                let element = module.structural_type(*element)?;
                match &element.shape {
                    StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
                        if integer.sign() == IntegerSign::Unsigned && integer.bits() == Some(8) =>
                    {
                        Some(WitType::ListU8)
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => None,
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => None,
        },
        WasmTypeLayoutKind::Record { fields } => {
            visiting.push(struct_id);
            let mut wit_fields = Vec::with_capacity(fields.len());
            let mut used_names = FlatSet::new();
            let decl_fields = decl.and_then(|d| match &d.shape {
                StructuralTypeShape::Record { fields, .. } => Some(fields.as_slice()),
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => None,
            });
            for (idx, fl) in fields.iter().enumerate() {
                let raw_fname = decl_fields
                    .and_then(|dfs| {
                        dfs.get(idx)
                            .filter(|f| f.id == fl.id)
                            .or_else(|| dfs.iter().find(|f| f.id == fl.id))
                    })
                    .and_then(|f| module.identities.text(f.identity))
                    .unwrap_or("field");
                let mut fname = to_kebab_ident(raw_fname, &format!("f{idx}"));
                if !used_names.insert(fname.clone()) {
                    fname = format!("{fname}-{idx}");
                    used_names.insert(fname.clone());
                }
                let fty = if let Some(sc) = fl.field_type.scalar_type() {
                    scalar_to_wit_type(sc, is_memory64)
                } else {
                    match &fl.field_type {
                        terminal_psi::StructuralFieldType::Structural(sub_id) => {
                            match structural_to_wit_type(
                                *sub_id,
                                module,
                                layouts,
                                is_memory64,
                                visiting,
                            ) {
                                Some(t) => t,
                                None => {
                                    visiting.pop();
                                    return None;
                                }
                            }
                        }
                        terminal_psi::StructuralFieldType::Erased { .. } => continue,
                        terminal_psi::StructuralFieldType::Scalar(_)
                        | terminal_psi::StructuralFieldType::Atomic(_)
                        | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                        | terminal_psi::StructuralFieldType::BoundedInteger(_)
                        | terminal_psi::StructuralFieldType::RefinedScalar(_)
                        | terminal_psi::StructuralFieldType::IeeeFloat(_)
                        | terminal_psi::StructuralFieldType::ByteSequence(_)
                        | terminal_psi::StructuralFieldType::PredicateByteSequence { .. } => {
                            visiting.pop();
                            return None;
                        }
                    }
                };
                wit_fields.push(WitRecordField {
                    name: fname.into(),
                    ty: fty,
                    omega_offset: fl.offset,
                });
            }
            visiting.pop();
            let fallback_rec = to_kebab_ident(&format!("{struct_id:?}"), "record");
            let rec_name = to_kebab_ident(
                raw_name.rsplit("::").next().unwrap_or(raw_name),
                &fallback_rec,
            );
            Some(WitType::Record {
                name: rec_name.into(),
                fields: wit_fields,
            })
        }
        WasmTypeLayoutKind::Empty
        | WasmTypeLayoutKind::PointerSized
        | WasmTypeLayoutKind::Reference(_)
        | WasmTypeLayoutKind::FixedBytes { .. }
        | WasmTypeLayoutKind::Sum { .. } => None,
    }
}

// Avoids allocating a sort index when there is at most one lookup, a tiny slice, or the input
// is already sorted by `MachineId`.
enum AbstractFunctionIndex<'a, T> {
    Linear(&'a [T]),
    DirectSorted(&'a [T]),
    Sorted {
        items: &'a [T],
        order: Vec<(semantic_vocabulary::MachineId, usize)>,
    },
}

impl<'a, T> AbstractFunctionIndex<'a, T> {
    fn new(
        items: &'a [T],
        query_count: usize,
        key_of: impl Fn(&T) -> semantic_vocabulary::MachineId,
    ) -> Self {
        if query_count <= 1 || items.len() <= 4 {
            return Self::Linear(items);
        }
        if items.is_sorted_by_key(&key_of) {
            return Self::DirectSorted(items);
        }
        let mut order: Vec<_> = items
            .iter()
            .enumerate()
            .map(|(idx, item)| (key_of(item), idx))
            .collect();
        order.sort_by_key(|&(id, _)| id);
        Self::Sorted { items, order }
    }

    fn find(
        &self,
        machine: semantic_vocabulary::MachineId,
        key_of: impl Fn(&T) -> semantic_vocabulary::MachineId,
    ) -> Option<&'a T> {
        match self {
            Self::Linear(items) => items.iter().find(|item| key_of(item) == machine),
            Self::DirectSorted(items) => {
                let pos = items.partition_point(|item| key_of(item) < machine);
                items.get(pos).filter(|item| key_of(item) == machine)
            }
            Self::Sorted { items, order } => {
                let pos = order.partition_point(|&(id, _)| id < machine);
                order
                    .get(pos)
                    .filter(|&&(id, _)| id == machine)
                    .map(|&(_, idx)| &items[idx])
            }
        }
    }
}

/// Plans Canonical ABI WIT exports and synthesizes wrapper functions into `functions`
/// whenever an exported Omega machine takes or returns structural values (`string`,
/// `list<u8>`, `record`), or has `> 16` flat parameters.
pub(crate) fn prepare_wit_exports(
    export_specs: &[WasmExportSpec],
    plan: &target_lowering::stack::StackBodyPlan<'_>,
    layouts: &WasmLayouts,
    fn_metas: &crate::wasm::id_table::FlatIdMap<
        semantic_vocabulary::MachineId,
        CompiledFunctionMeta,
    >,
    imported_count: u32,
    cabi_realloc_func_idx: u32,
    stack_limit: u64,
    is_memory64: bool,
    types: &mut Vec<FuncType>,
    functions: &mut Vec<DefinedFunction>,
    core_exports: &mut Vec<crate::wasm::codec::Export>,
    exported_names: &mut FlatSet<String>,
) -> Result<Vec<WitExportSpec>, Vec<diagnostics::Diagnostic>> {
    let mut out = Vec::new();
    let mut used_wit_names = FlatSet::new();
    let fn_index = AbstractFunctionIndex::new(&plan.functions, export_specs.len(), |f| f.machine);

    for spec in export_specs {
        let Some(meta) = fn_metas.get(&spec.machine_id) else {
            continue;
        };
        let Some(abs_fn) = fn_index.find(spec.machine_id, |f| f.machine) else {
            continue;
        };
        let mut wit_name = to_kebab_ident(&spec.export_name, "export");
        if !used_wit_names.insert(wit_name.clone()) {
            let mut n = 2usize;
            loop {
                let cand = format!("{wit_name}-{n}");
                if used_wit_names.insert(cand.clone()) {
                    wit_name = cand;
                    break;
                }
                n += 1;
            }
        }

        let (param_order, _) = plan
            .abi()
            .function(spec.machine_id)
            .ok_or_else(|| vec![diagnostics::Diagnostic::error("missing WIT export ABI")])?;
        let mut wit_params = Vec::with_capacity(param_order.len());
        let mut scalar_idx = 0usize;
        let mut struct_idx = 0usize;
        let mut unsupported = false;
        for (arg_pos, kind) in param_order.iter().enumerate() {
            match kind {
                BoundaryParameterKind::Scalar => {
                    let p = &abs_fn.parameters[scalar_idx];
                    wit_params.push(WitParamSpec {
                        name: format!("p{arg_pos}").into(),
                        ty: scalar_to_wit_type(p.scalar_type, is_memory64),
                        is_structural: false,
                        structural_type: None,
                        group_index: scalar_idx,
                    });
                    scalar_idx += 1;
                }
                BoundaryParameterKind::Structural => {
                    let sp = &abs_fn.structural_parameters[struct_idx];
                    let mut visiting = Vec::new();
                    if let Some(wty) = structural_to_wit_type(
                        sp.structural_type,
                        plan,
                        layouts,
                        is_memory64,
                        &mut visiting,
                    ) {
                        wit_params.push(WitParamSpec {
                            name: format!("p{arg_pos}").into(),
                            ty: wty,
                            is_structural: true,
                            structural_type: Some(sp.structural_type),
                            group_index: struct_idx,
                        });
                    } else {
                        unsupported = true;
                        break;
                    }
                    struct_idx += 1;
                }
            }
        }

        let wit_result: Option<(WitType, bool)> = match &abs_fn.result {
            AbstractFunctionResult::Unit => None,
            AbstractFunctionResult::Scalar(r) => {
                Some((scalar_to_wit_type(r.scalar_type, is_memory64), false))
            }
            AbstractFunctionResult::Structural(s) => {
                let mut visiting = Vec::new();
                if meta.sret_size.is_none() {
                    None
                } else if let Some(wty) = structural_to_wit_type(
                    s.structural_type,
                    plan,
                    layouts,
                    is_memory64,
                    &mut visiting,
                ) {
                    Some((wty, true))
                } else {
                    unsupported = true;
                    None
                }
            }
        };

        if unsupported {
            // Fall back to direct flat scalar mapping matching the core function signature.
            let mut fallback_params = Vec::new();
            for (i, vt) in meta.sig.params.iter().enumerate() {
                fallback_params.push(WitParamSpec {
                    name: format!("p{i}").into(),
                    ty: val_type_to_wit(*vt),
                    is_structural: false,
                    structural_type: None,
                    group_index: i,
                });
            }
            let fallback_res = meta
                .sig
                .results
                .first()
                .map(|vt| (val_type_to_wit(*vt), false));
            let abi_plan = evaluate_wit_canonical_abi(&fallback_params, fallback_res.as_ref())?;
            let (core_export_name, core_func_idx) = if abi_plan.indirect_params {
                synthesize_wit_export_adapter(
                    &spec.export_name,
                    meta,
                    abs_fn,
                    &fallback_params,
                    fallback_res.as_ref().map(|(t, s)| (t, *s)),
                    &abi_plan,
                    layouts,
                    cabi_realloc_func_idx,
                    imported_count,
                    stack_limit,
                    is_memory64,
                    types,
                    functions,
                    core_exports,
                    exported_names,
                )
            } else {
                (spec.export_name.clone(), meta.wasm_func_idx)
            };
            out.push(WitExportSpec {
                raw_export_name: spec.export_name.clone(),
                wit_name: wit_name.into(),
                core_export_name,
                core_func_idx,
                params: fallback_params,
                result: fallback_res,
                needs_memory: abi_plan.needs_memory,
                needs_realloc: false,
                needs_utf8: false,
            });
            continue;
        }

        let abi_plan = evaluate_wit_canonical_abi(&wit_params, wit_result.as_ref())?;
        let has_structural = wit_params.iter().any(|p| p.is_structural)
            || wit_result.as_ref().is_some_and(|(_, is_st)| *is_st);
        let needs_utf8 = wit_params.iter().any(|p| p.ty.contains_string())
            || wit_result
                .as_ref()
                .is_some_and(|(t, _)| t.contains_string());
        let needs_memory = abi_plan.needs_memory;
        let needs_realloc = wit_params.iter().any(|p| p.ty.contains_memory());

        let (core_export_name, core_func_idx) = if has_structural || abi_plan.indirect_params {
            synthesize_wit_export_adapter(
                &spec.export_name,
                meta,
                abs_fn,
                &wit_params,
                wit_result.as_ref().map(|(t, s)| (t, *s)),
                &abi_plan,
                layouts,
                cabi_realloc_func_idx,
                imported_count,
                stack_limit,
                is_memory64,
                types,
                functions,
                core_exports,
                exported_names,
            )
        } else {
            (spec.export_name.clone(), meta.wasm_func_idx)
        };

        out.push(WitExportSpec {
            raw_export_name: spec.export_name.clone(),
            wit_name: wit_name.into(),
            core_export_name,
            core_func_idx,
            params: wit_params,
            result: wit_result,
            needs_memory,
            needs_realloc,
            needs_utf8,
        });
    }

    Ok(out)
}

fn val_type_to_wit(vt: ValType) -> WitType {
    match vt {
        ValType::I32 => WitType::S32,
        ValType::I64 => WitType::S64,
        ValType::F32 => WitType::F32,
        ValType::F64 => WitType::F64,
        ValType::V128 | ValType::FuncRef | ValType::ExternRef => WitType::U32,
    }
}

fn wit_type_value_shape(ty: &WitType) -> calling_conventions::ValueShape {
    match ty {
        WitType::Bool | WitType::S8 | WitType::U8 => calling_conventions::ValueShape::integer(1, 1),
        WitType::S16 | WitType::U16 => calling_conventions::ValueShape::integer(2, 2),
        WitType::S32 | WitType::U32 | WitType::Char => {
            calling_conventions::ValueShape::integer(4, 4)
        }
        WitType::S64 | WitType::U64 => calling_conventions::ValueShape::integer(8, 8),
        WitType::F32 => calling_conventions::ValueShape::float(4),
        WitType::F64 => calling_conventions::ValueShape::float(8),
        WitType::String | WitType::ListU8 | WitType::Record { .. } => {
            let (byte_size, alignment) = ty.cabi_size_align();
            calling_conventions::ValueShape::integer(
                byte_size.max(1),
                u16::try_from(alignment.max(1)).unwrap_or(1),
            )
        }
    }
}

fn evaluate_wit_canonical_abi(
    params: &[WitParamSpec],
    result: Option<&(WitType, bool)>,
) -> Result<calling_conventions::WasmCanonicalAbiEntryPlan, Vec<diagnostics::Diagnostic>> {
    let signature = calling_conventions::CallSignature {
        parameters: params
            .iter()
            .map(|param| wit_type_value_shape(&param.ty))
            .collect(),
        result: result.map(|(ty, _)| wit_type_value_shape(ty)),
    };
    let flat_param_counts: Vec<usize> = params.iter().map(|param| param.ty.flat_len()).collect();
    let flat_result_count = result.map_or(0, |(ty, _)| ty.flat_len());
    let has_memory_param = params.iter().any(|param| param.ty.contains_memory());
    let has_memory_result = result.is_some_and(|(ty, _)| ty.contains_memory());
    calling_conventions::evaluate_wasm_canonical_abi_entry(
        &signature,
        &flat_param_counts,
        flat_result_count,
        has_memory_param,
        has_memory_result,
    )
    .map_err(|diagnostic| vec![diagnostics::Diagnostic::error(&*diagnostic.0)])
}

fn synthesize_wit_export_adapter(
    raw_name: &str,
    meta: &CompiledFunctionMeta,
    abs_fn: &AbstractFunction,
    wit_params: &[WitParamSpec],
    wit_result: Option<(&WitType, bool)>,
    abi_plan: &calling_conventions::WasmCanonicalAbiEntryPlan,
    layouts: &WasmLayouts,
    cabi_realloc_func_idx: u32,
    imported_count: u32,
    stack_limit: u64,
    is_memory64: bool,
    types: &mut Vec<FuncType>,
    functions: &mut Vec<DefinedFunction>,
    core_exports: &mut Vec<crate::wasm::codec::Export>,
    exported_names: &mut FlatSet<String>,
) -> (std::sync::Arc<str>, u32) {
    let mut flat_params = Vec::new();
    for p in wit_params {
        p.ty.push_flat_val_types(&mut flat_params);
    }
    // Canonical ABI indirect/flat selection is owned by `call_plan_evaluation.rs`.
    let indirect_params = abi_plan.indirect_params;
    let core_params = if indirect_params {
        vec![ValType::I32]
    } else {
        flat_params
    };

    let indirect_result = abi_plan.indirect_result;
    let core_results = match wit_result {
        None => Vec::new(),
        Some((t, _)) if !indirect_result => {
            let mut r = Vec::new();
            t.push_flat_val_types(&mut r);
            r
        }
        Some(_) => vec![ValType::I32],
    };

    let sig = FuncType {
        params: core_params.clone(),
        results: core_results,
    };
    let type_idx = intern_type_vec(types, sig);

    // Local indices: params first, then allocated scratch locals.
    let mut locals = Vec::<ValType>::new();
    let mut next_local = core_params.len() as u32;
    let mut alloc_local = |vt: ValType| -> u32 {
        let idx = next_local;
        next_local += 1;
        locals.push(vt);
        idx
    };

    let frame_base_local = alloc_local(if is_memory64 {
        ValType::I64
    } else {
        ValType::I32
    });

    // Compute shadow frame slots for every structural param and optional sret.
    let mut frame_cursor = 0u64;
    let mut struct_param_offsets = vec![0u64; abs_fn.structural_parameters.len()];
    for p in wit_params {
        if let Some(st_id) = p.structural_type {
            let (sz, al) = layouts
                .get(st_id)
                .map_or((8, 4), |l| (l.size.max(1), l.align.max(1)));
            frame_cursor = align_up(frame_cursor, al);
            struct_param_offsets[p.group_index] = frame_cursor;
            frame_cursor += sz;
        }
    }
    let sret_offset = if let Some(sret_sz) = meta.sret_size {
        frame_cursor = align_up(frame_cursor, 8);
        let off = frame_cursor;
        frame_cursor += sret_sz.max(8);
        Some(off)
    } else {
        None
    };
    let frame_size = if frame_cursor == 0 {
        0
    } else {
        align_up(frame_cursor, 16)
    };

    let mut body = Vec::new();
    if frame_size > 0 {
        emit_shadow_stack_prologue(
            frame_size,
            stack_limit,
            is_memory64,
            frame_base_local,
            &mut body,
        );
    }

    // Track scalar param locals and store structural parameters into their frame buffers.
    let mut scalar_locals: Vec<u32> = vec![0; abs_fn.parameters.len()];
    let mut flat_local_cursor = 0u32;
    let mut mem_param_cursor = 0u32;
    for p in wit_params {
        if !p.is_structural {
            let core_vt = if indirect_params {
                let (sz, al) = p.ty.cabi_size_align();
                mem_param_cursor = align_u32(mem_param_cursor, al);
                let val_vt =
                    scalar_to_val_type(abs_fn.parameters[p.group_index].scalar_type, is_memory64);
                let l = alloc_local(val_vt);
                body.push(Instruction::LocalGet(0));
                emit_load_wit_scalar(&p.ty, mem_param_cursor as u64, &mut body);
                if val_vt == ValType::I64
                    && matches!(
                        p.ty,
                        WitType::S8
                            | WitType::U8
                            | WitType::S16
                            | WitType::U16
                            | WitType::S32
                            | WitType::U32
                            | WitType::Bool
                            | WitType::Char
                    )
                {
                    if matches!(p.ty, WitType::S8 | WitType::S16 | WitType::S32) {
                        body.push(Instruction::I64ExtendI32S);
                    } else {
                        body.push(Instruction::I64ExtendI32U);
                    }
                }
                body.push(Instruction::LocalSet(l));
                mem_param_cursor += sz;
                l
            } else {
                let l = flat_local_cursor;
                flat_local_cursor += 1;
                l
            };
            scalar_locals[p.group_index] = core_vt;
        } else {
            let frame_off = struct_param_offsets[p.group_index];
            if indirect_params {
                let (sz, al) = p.ty.cabi_size_align();
                mem_param_cursor = align_u32(mem_param_cursor, al);
                emit_copy_wit_mem_to_omega_mem(
                    &p.ty,
                    0,
                    mem_param_cursor as u64,
                    frame_base_local,
                    frame_off,
                    is_memory64,
                    &mut body,
                );
                mem_param_cursor += sz;
            } else {
                emit_store_wit_flat_to_omega_mem(
                    &p.ty,
                    &mut flat_local_cursor,
                    frame_base_local,
                    frame_off,
                    is_memory64,
                    &mut body,
                );
            }
        }
    }

    // Push core callee arguments: scalars, then structurals, then sret.
    for &sl in &scalar_locals {
        body.push(Instruction::LocalGet(sl));
    }
    for &off in &struct_param_offsets {
        body.push(Instruction::LocalGet(frame_base_local));
        if off > 0 {
            if is_memory64 {
                body.push(Instruction::I64Const(off as i64));
                body.push(Instruction::I64Add);
            } else {
                body.push(Instruction::I32Const(off as i32));
                body.push(Instruction::I32Add);
            }
        }
    }
    if let Some(off) = sret_offset {
        body.push(Instruction::LocalGet(frame_base_local));
        if off > 0 {
            if is_memory64 {
                body.push(Instruction::I64Const(off as i64));
                body.push(Instruction::I64Add);
            } else {
                body.push(Instruction::I32Const(off as i32));
                body.push(Instruction::I32Add);
            }
        }
    }

    body.push(Instruction::Call(meta.wasm_func_idx));

    // Materialize return value BEFORE restoring shadow stack frame!
    let ret_local = match wit_result {
        None => None,
        Some((_, false)) => {
            // Core function returned the scalar directly on the stack.
            let vt = meta.sig.results.first().copied().unwrap_or(ValType::I32);
            let rl = alloc_local(vt);
            body.push(Instruction::LocalSet(rl));
            Some(rl)
        }
        Some((ret_wit, true)) => {
            let sret_off = sret_offset.unwrap_or(0);
            if !indirect_result {
                let mut tmp = Vec::new();
                ret_wit.push_flat_val_types(&mut tmp);
                let vt = tmp.first().copied().unwrap_or(ValType::I32);
                let rl = alloc_local(vt);
                body.push(Instruction::LocalGet(frame_base_local));
                let omega_off = match ret_wit {
                    WitType::Record { fields, .. } if fields.len() == 1 => fields[0].omega_offset,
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
                    | WitType::ListU8
                    | WitType::Record { .. } => 0,
                };
                emit_load_wit_scalar(ret_wit, sret_off + omega_off, &mut body);
                body.push(Instruction::LocalSet(rl));
                Some(rl)
            } else {
                // Allocate Canonical ABI result buffer via cabi_realloc so it survives stack pop.
                let (cabi_sz, cabi_al) = ret_wit.cabi_size_align();
                let ret_ptr_local = alloc_local(ValType::I32);
                body.push(Instruction::I32Const(0));
                body.push(Instruction::I32Const(0));
                body.push(Instruction::I32Const(cabi_al as i32));
                body.push(Instruction::I32Const(cabi_sz as i32));
                body.push(Instruction::Call(cabi_realloc_func_idx));
                body.push(Instruction::LocalSet(ret_ptr_local));

                let tmp_ptr = alloc_local(ValType::I32);
                let tmp_len = alloc_local(ValType::I32);
                let tmp_dst = alloc_local(ValType::I32);
                emit_copy_omega_mem_to_cabi_ret(
                    ret_wit,
                    frame_base_local,
                    sret_off,
                    ret_ptr_local,
                    0,
                    cabi_realloc_func_idx,
                    tmp_ptr,
                    tmp_len,
                    tmp_dst,
                    is_memory64,
                    &mut body,
                );
                Some(ret_ptr_local)
            }
        }
    };

    if frame_size > 0 {
        emit_shadow_stack_epilogue(frame_size, is_memory64, &mut body);
    }
    if let Some(rl) = ret_local {
        body.push(Instruction::LocalGet(rl));
    }

    let mut core_name = format!("__wit_export_{raw_name}");
    while !exported_names.insert(core_name.clone()) {
        core_name.push('_');
    }
    let core_name: std::sync::Arc<str> = core_name.into();
    let func_idx = imported_count + functions.len() as u32;
    functions.push(DefinedFunction {
        type_idx,
        name: Some(std::sync::Arc::clone(&core_name)),
        locals,
        body,
    });
    core_exports.push(crate::wasm::codec::Export {
        name: std::sync::Arc::clone(&core_name),
        kind: crate::wasm::codec::ExportKind::Func,
        index: func_idx,
    });

    (core_name, func_idx)
}

fn emit_load_wit_scalar(ty: &WitType, offset: u64, body: &mut Vec<Instruction>) {
    let mem0 = MemArg { align: 0, offset };
    match ty {
        WitType::Bool | WitType::U8 => body.push(Instruction::I32Load8U(mem0)),
        WitType::S8 => body.push(Instruction::I32Load8S(mem0)),
        WitType::U16 => body.push(Instruction::I32Load16U(mem0)),
        WitType::S16 => body.push(Instruction::I32Load16S(mem0)),
        WitType::S32 | WitType::U32 | WitType::Char => body.push(Instruction::I32Load(mem0)),
        WitType::S64 | WitType::U64 => body.push(Instruction::I64Load(mem0)),
        WitType::F32 => body.push(Instruction::F32Load(mem0)),
        WitType::F64 => body.push(Instruction::F64Load(mem0)),
        WitType::Record { fields, .. } if fields.len() == 1 => {
            emit_load_wit_scalar(&fields[0].ty, offset, body);
        }
        WitType::String | WitType::ListU8 | WitType::Record { .. } => {
            body.push(Instruction::I32Load(mem0))
        }
    }
}

fn emit_store_wit_scalar(ty: &WitType, offset: u64, body: &mut Vec<Instruction>) {
    let mem0 = MemArg { align: 0, offset };
    match ty {
        WitType::Bool | WitType::U8 | WitType::S8 => body.push(Instruction::I32Store8(mem0)),
        WitType::U16 | WitType::S16 => body.push(Instruction::I32Store16(mem0)),
        WitType::S32 | WitType::U32 | WitType::Char => body.push(Instruction::I32Store(mem0)),
        WitType::S64 | WitType::U64 => body.push(Instruction::I64Store(mem0)),
        WitType::F32 => body.push(Instruction::F32Store(mem0)),
        WitType::F64 => body.push(Instruction::F64Store(mem0)),
        WitType::String | WitType::ListU8 | WitType::Record { .. } => {
            body.push(Instruction::I32Store(mem0))
        }
    }
}

fn emit_store_wit_flat_to_omega_mem(
    ty: &WitType,
    flat_cursor: &mut u32,
    dst_base_local: u32,
    dst_offset: u64,
    is_memory64: bool,
    body: &mut Vec<Instruction>,
) {
    match ty {
        WitType::String | WitType::ListU8 => {
            let ptr_local = *flat_cursor;
            let len_local = *flat_cursor + 1;
            *flat_cursor += 2;
            let ptr_size = if is_memory64 { 8 } else { 4 };
            // ptr at offset + 0
            body.push(Instruction::LocalGet(dst_base_local));
            body.push(Instruction::LocalGet(ptr_local));
            if is_memory64 {
                body.push(Instruction::I64ExtendI32U);
                body.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: dst_offset,
                }));
            } else {
                body.push(Instruction::I32Store(MemArg {
                    align: 0,
                    offset: dst_offset,
                }));
            }
            // len at offset + ptr_size
            body.push(Instruction::LocalGet(dst_base_local));
            body.push(Instruction::LocalGet(len_local));
            if is_memory64 {
                body.push(Instruction::I64ExtendI32U);
                body.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: dst_offset + ptr_size,
                }));
            } else {
                body.push(Instruction::I32Store(MemArg {
                    align: 0,
                    offset: dst_offset + ptr_size,
                }));
            }
        }
        WitType::Record { fields, .. } => {
            for f in fields {
                emit_store_wit_flat_to_omega_mem(
                    &f.ty,
                    flat_cursor,
                    dst_base_local,
                    dst_offset + f.omega_offset,
                    is_memory64,
                    body,
                );
            }
        }
        scalar @ WitType::Bool
        | scalar @ WitType::S8
        | scalar @ WitType::U8
        | scalar @ WitType::S16
        | scalar @ WitType::U16
        | scalar @ WitType::S32
        | scalar @ WitType::U32
        | scalar @ WitType::S64
        | scalar @ WitType::U64
        | scalar @ WitType::F32
        | scalar @ WitType::F64
        | scalar @ WitType::Char => {
            let val_local = *flat_cursor;
            *flat_cursor += 1;
            body.push(Instruction::LocalGet(dst_base_local));
            body.push(Instruction::LocalGet(val_local));
            emit_store_wit_scalar(scalar, dst_offset, body);
        }
    }
}

fn emit_copy_wit_mem_to_omega_mem(
    ty: &WitType,
    src_base_local: u32,
    src_offset: u64,
    dst_base_local: u32,
    dst_offset: u64,
    is_memory64: bool,
    body: &mut Vec<Instruction>,
) {
    match ty {
        WitType::String | WitType::ListU8 => {
            let ptr_size = if is_memory64 { 8 } else { 4 };
            // Copy ptr
            body.push(Instruction::LocalGet(dst_base_local));
            body.push(Instruction::LocalGet(src_base_local));
            body.push(Instruction::I32Load(MemArg {
                align: 0,
                offset: src_offset,
            }));
            if is_memory64 {
                body.push(Instruction::I64ExtendI32U);
                body.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: dst_offset,
                }));
            } else {
                body.push(Instruction::I32Store(MemArg {
                    align: 0,
                    offset: dst_offset,
                }));
            }
            // Copy len
            body.push(Instruction::LocalGet(dst_base_local));
            body.push(Instruction::LocalGet(src_base_local));
            body.push(Instruction::I32Load(MemArg {
                align: 0,
                offset: src_offset + 4,
            }));
            if is_memory64 {
                body.push(Instruction::I64ExtendI32U);
                body.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: dst_offset + ptr_size,
                }));
            } else {
                body.push(Instruction::I32Store(MemArg {
                    align: 0,
                    offset: dst_offset + ptr_size,
                }));
            }
        }
        WitType::Record { fields, .. } => {
            let mut cabi_cursor = 0u32;
            for f in fields {
                let (sz, al) = f.ty.cabi_size_align();
                cabi_cursor = align_u32(cabi_cursor, al);
                emit_copy_wit_mem_to_omega_mem(
                    &f.ty,
                    src_base_local,
                    src_offset + cabi_cursor as u64,
                    dst_base_local,
                    dst_offset + f.omega_offset,
                    is_memory64,
                    body,
                );
                cabi_cursor += sz;
            }
        }
        scalar @ WitType::Bool
        | scalar @ WitType::S8
        | scalar @ WitType::U8
        | scalar @ WitType::S16
        | scalar @ WitType::U16
        | scalar @ WitType::S32
        | scalar @ WitType::U32
        | scalar @ WitType::S64
        | scalar @ WitType::U64
        | scalar @ WitType::F32
        | scalar @ WitType::F64
        | scalar @ WitType::Char => {
            body.push(Instruction::LocalGet(dst_base_local));
            body.push(Instruction::LocalGet(src_base_local));
            emit_load_wit_scalar(scalar, src_offset, body);
            emit_store_wit_scalar(scalar, dst_offset, body);
        }
    }
}

fn emit_copy_omega_mem_to_cabi_ret(
    ty: &WitType,
    src_base_local: u32,
    src_offset: u64,
    dst_base_local: u32,
    dst_offset: u64,
    cabi_realloc_func_idx: u32,
    tmp_ptr: u32,
    tmp_len: u32,
    tmp_dst: u32,
    is_memory64: bool,
    body: &mut Vec<Instruction>,
) {
    match ty {
        WitType::String | WitType::ListU8 => {
            let ptr_size = if is_memory64 { 8 } else { 4 };
            // Load (ptr, len) from Omega fat descriptor
            body.push(Instruction::LocalGet(src_base_local));
            if is_memory64 {
                body.push(Instruction::I64Load(MemArg {
                    align: 0,
                    offset: src_offset,
                }));
                body.push(Instruction::I32WrapI64);
            } else {
                body.push(Instruction::I32Load(MemArg {
                    align: 0,
                    offset: src_offset,
                }));
            }
            body.push(Instruction::LocalSet(tmp_ptr));

            body.push(Instruction::LocalGet(src_base_local));
            if is_memory64 {
                body.push(Instruction::I64Load(MemArg {
                    align: 0,
                    offset: src_offset + ptr_size,
                }));
                body.push(Instruction::I32WrapI64);
            } else {
                body.push(Instruction::I32Load(MemArg {
                    align: 0,
                    offset: src_offset + ptr_size,
                }));
            }
            body.push(Instruction::LocalSet(tmp_len));

            // Allocate Canonical ABI payload copy via cabi_realloc(0, 0, 1, tmp_len)
            body.push(Instruction::I32Const(0));
            body.push(Instruction::I32Const(0));
            body.push(Instruction::I32Const(1));
            body.push(Instruction::LocalGet(tmp_len));
            body.push(Instruction::Call(cabi_realloc_func_idx));
            body.push(Instruction::LocalSet(tmp_dst));

            body.push(Instruction::LocalGet(tmp_dst));
            body.push(Instruction::LocalGet(tmp_ptr));
            body.push(Instruction::LocalGet(tmp_len));
            body.push(Instruction::MemoryCopy {
                dst_mem: 0,
                src_mem: 0,
            });

            // Store (tmp_dst, tmp_len) in Canonical ABI ret buffer
            body.push(Instruction::LocalGet(dst_base_local));
            body.push(Instruction::LocalGet(tmp_dst));
            body.push(Instruction::I32Store(MemArg {
                align: 0,
                offset: dst_offset,
            }));
            body.push(Instruction::LocalGet(dst_base_local));
            body.push(Instruction::LocalGet(tmp_len));
            body.push(Instruction::I32Store(MemArg {
                align: 0,
                offset: dst_offset + 4,
            }));
        }
        WitType::Record { fields, .. } => {
            let mut cabi_cursor = 0u32;
            for f in fields {
                let (sz, al) = f.ty.cabi_size_align();
                cabi_cursor = align_u32(cabi_cursor, al);
                emit_copy_omega_mem_to_cabi_ret(
                    &f.ty,
                    src_base_local,
                    src_offset + f.omega_offset,
                    dst_base_local,
                    dst_offset + cabi_cursor as u64,
                    cabi_realloc_func_idx,
                    tmp_ptr,
                    tmp_len,
                    tmp_dst,
                    is_memory64,
                    body,
                );
                cabi_cursor += sz;
            }
        }
        scalar @ WitType::Bool
        | scalar @ WitType::S8
        | scalar @ WitType::U8
        | scalar @ WitType::S16
        | scalar @ WitType::U16
        | scalar @ WitType::S32
        | scalar @ WitType::U32
        | scalar @ WitType::S64
        | scalar @ WitType::U64
        | scalar @ WitType::F32
        | scalar @ WitType::F64
        | scalar @ WitType::Char => {
            body.push(Instruction::LocalGet(dst_base_local));
            body.push(Instruction::LocalGet(src_base_local));
            emit_load_wit_scalar(scalar, src_offset, body);
            emit_store_wit_scalar(scalar, dst_offset, body);
        }
    }
}

fn align_u32(v: u32, align: u32) -> u32 {
    let a = align.max(1);
    (v + a - 1) & !(a - 1)
}

// WIT explicit identifiers use a leading % in source only. Keep the binary
// component names and the type names of built-in scalars unchanged.
fn wit_identifier(name: &str) -> std::borrow::Cow<'_, str> {
    // Keywords from the WebAssembly Component Model WIT lexical grammar.
    match name {
        "use" | "type" | "func" | "u8" | "u16" | "u32" | "u64" | "s8" | "s16" | "s32" | "s64"
        | "f32" | "f64" | "char" | "resource" | "own" | "borrow" | "record" | "flags"
        | "variant" | "enum" | "bool" | "string" | "option" | "result" | "future" | "stream"
        | "error-context" | "list" | "map" | "as" | "from" | "static" | "interface" | "tuple"
        | "world" | "import" | "export" | "package" | "constructor" | "include" | "with"
        | "async" => std::borrow::Cow::Owned(format!("%{name}")),
        _ => std::borrow::Cow::Borrowed(name),
    }
}

/// Formats deterministic WIT world text (`package omega:<name>@0.1.0; world <name> { ... }`).
pub fn render_wit_document(
    package_name: &str,
    has_run_export: bool,
    wit_exports: &[WitExportSpec],
) -> String {
    use core::fmt::Write as _;

    let normalized = to_kebab_ident(package_name, "component");
    let pkg = wit_identifier(&normalized);
    let mut records = FlatMap::<&str, &[WitRecordField]>::new();
    for exp in wit_exports {
        for param in &exp.params {
            param.ty.collect_records_borrowed(&mut records);
        }
        if let Some((ret, _)) = &exp.result {
            ret.collect_records_borrowed(&mut records);
        }
    }

    let mut out = String::with_capacity(128 + records.len() * 64 + wit_exports.len() * 64);
    let _ = writeln!(out, "package omega:{pkg}@0.1.0;\n");
    let _ = writeln!(out, "world {pkg} {{");
    for (rec_name, fields) in &records {
        let _ = writeln!(out, "  record {} {{", wit_identifier(rec_name));
        for field in *fields {
            let _ = writeln!(
                out,
                "    {}: {},",
                wit_identifier(&field.name),
                field.ty.wit_syntax()
            );
        }
        out.push_str("  }\n");
    }
    if !records.is_empty() && (!wit_exports.is_empty() || has_run_export) {
        out.push('\n');
    }
    if has_run_export {
        out.push_str("  export wasi:cli/run@0.2.0;\n");
    }
    for exp in wit_exports {
        let _ = write!(out, "  export {}: func(", wit_identifier(&exp.wit_name));
        for (param_index, param) in exp.params.iter().enumerate() {
            if param_index > 0 {
                out.push_str(", ");
            }
            let _ = write!(
                out,
                "{}: {}",
                wit_identifier(&param.name),
                param.ty.wit_syntax()
            );
        }
        out.push(')');
        if let Some((ret, _)) = &exp.result {
            let _ = write!(out, " -> {}", ret.wit_syntax());
        }
        out.push_str(";\n");
    }
    out.push_str("}\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wit_keywords_are_escaped_only_in_identifier_positions() {
        let record = WitType::Record {
            name: "result".into(),
            fields: vec![WitRecordField {
                name: "string".into(),
                ty: WitType::String,
                omega_offset: 0,
            }],
        };
        let export = WitExportSpec {
            raw_export_name: "import".into(),
            wit_name: "import".into(),
            core_export_name: "import".into(),
            core_func_idx: 0,
            params: vec![WitParamSpec {
                name: "type".into(),
                ty: record.clone(),
                is_structural: true,
                structural_type: None,
                group_index: 0,
            }],
            result: Some((record, true)),
            needs_memory: true,
            needs_realloc: true,
            needs_utf8: true,
        };
        assert_eq!(
            render_wit_document("World", false, &[export]),
            "package omega:%world@0.1.0;\n\nworld %world {\n  record %result {\n    %string: string,\n  }\n\n  export %import: func(%type: %result) -> %result;\n}\n"
        );
    }

    #[test]
    fn to_kebab_ident_normalizes_camel_snake_digits_and_empty() {
        assert_eq!(
            to_kebab_ident("parseHttpHeader", "item"),
            "parse-http-header"
        );
        assert_eq!(
            to_kebab_ident("foo__bar::baz.qux---", "item"),
            "foo-bar-baz-qux"
        );
        assert_eq!(to_kebab_ident("2dPoint", "item"), "item-2d-point");
        assert_eq!(to_kebab_ident("___", "fallback"), "fallback");
    }

    #[test]
    fn wit_type_flat_len_and_render_wit_document_match_spec() {
        let rec = WitType::Record {
            name: std::sync::Arc::from("pair"),
            fields: vec![
                WitRecordField {
                    name: std::sync::Arc::from("label"),
                    ty: WitType::String,
                    omega_offset: 0,
                },
                WitRecordField {
                    name: std::sync::Arc::from("count"),
                    ty: WitType::U32,
                    omega_offset: 8,
                },
            ],
        };
        assert_eq!(WitType::U32.flat_len(), 1);
        assert_eq!(WitType::String.flat_len(), 2);
        assert_eq!(rec.flat_len(), 3);
        assert_eq!(rec.wit_syntax(), "pair");

        let exports = vec![WitExportSpec {
            raw_export_name: std::sync::Arc::from("sumPair"),
            wit_name: std::sync::Arc::from("sum-pair"),
            core_export_name: std::sync::Arc::from("sum_pair"),
            core_func_idx: 0,
            params: vec![WitParamSpec {
                name: std::sync::Arc::from("input"),
                ty: rec,
                is_structural: true,
                structural_type: None,
                group_index: 0,
            }],
            result: Some((WitType::U64, false)),
            needs_memory: true,
            needs_realloc: true,
            needs_utf8: true,
        }];
        let rendered = render_wit_document("MyPkg", true, &exports);
        assert!(rendered.starts_with("package omega:my-pkg@0.1.0;\n\nworld my-pkg {\n"));
        assert!(rendered.contains("  record pair {\n    label: string,\n    count: u32,\n  }\n"));
        assert!(rendered.contains("  export wasi:cli/run@0.2.0;\n"));
        assert!(rendered.contains("  export sum-pair: func(input: pair) -> u64;\n"));
    }

    #[test]
    fn abstract_function_index_agrees_across_all_modes() {
        let mid = |n: u64| semantic_vocabulary::MachineId::new(n).expect("non-zero");
        let sorted = [
            (mid(1), 10u32),
            (mid(2), 20),
            (mid(4), 40),
            (mid(5), 50),
            (mid(8), 80),
        ];
        let unsorted = [
            (mid(5), 50u32),
            (mid(1), 10),
            (mid(8), 80),
            (mid(2), 20),
            (mid(4), 40),
        ];

        let linear = AbstractFunctionIndex::new(&unsorted, 1, |&(id, _)| id);
        assert!(matches!(linear, AbstractFunctionIndex::Linear(_)));

        let direct = AbstractFunctionIndex::new(&sorted, 5, |&(id, _)| id);
        assert!(matches!(direct, AbstractFunctionIndex::DirectSorted(_)));

        let indexed = AbstractFunctionIndex::new(&unsorted, 5, |&(id, _)| id);
        assert!(matches!(indexed, AbstractFunctionIndex::Sorted { .. }));

        for raw in 1u64..=9u64 {
            let key = mid(raw);
            let expected = unsorted.iter().find(|&&(id, _)| id == key);
            assert_eq!(linear.find(key, |&(id, _)| id), expected);
            assert_eq!(direct.find(key, |&(id, _)| id), expected);
            assert_eq!(indexed.find(key, |&(id, _)| id), expected);
        }
    }
}
