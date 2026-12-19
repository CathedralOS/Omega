// Catalogs WASI Preview 2 (`0.2.0`) interfaces, computes their minimal transitive import closure, and emits component-level type/import declarations.

use crate::wasm::id_table::{FlatMap, FlatSet};

use crate::wasm::codec::{FuncType, Import, ValType};
use crate::wasm::component::model::{
    AliasTarget, ComponentAlias, ComponentBuilder, ComponentFuncType, ComponentImportDef,
    ComponentPrimType, ComponentSort, ComponentTypeDef, ComponentValType, DefinedType, ExternDesc,
    ExternName, InstanceDecl, TypeBound,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WasiP2Interface {
    IoError,
    IoPoll,
    IoStreams,
    ClocksWallClock,
    ClocksMonotonicClock,
    CliExit,
    CliEnvironment,
    CliStdin,
    CliStdout,
    CliStderr,
    FilesystemTypes,
    FilesystemPreopens,
}

impl WasiP2Interface {
    pub const COUNT: usize = 12;

    pub const ALL: [Self; Self::COUNT] = [
        Self::IoError,
        Self::IoPoll,
        Self::IoStreams,
        Self::ClocksWallClock,
        Self::ClocksMonotonicClock,
        Self::CliExit,
        Self::CliEnvironment,
        Self::CliStdin,
        Self::CliStdout,
        Self::CliStderr,
        Self::FilesystemTypes,
        Self::FilesystemPreopens,
    ];

    #[inline]
    pub const fn index(self) -> usize {
        self as usize
    }

    #[inline]
    pub const fn bit(self) -> u16 {
        1u16 << (self as u8)
    }

    pub fn from_module_name(name: &str) -> Option<Self> {
        match name {
            "wasi:io/error@0.2.0" => Some(Self::IoError),
            "wasi:io/poll@0.2.0" => Some(Self::IoPoll),
            "wasi:io/streams@0.2.0" => Some(Self::IoStreams),
            "wasi:clocks/wall-clock@0.2.0" => Some(Self::ClocksWallClock),
            "wasi:clocks/monotonic-clock@0.2.0" => Some(Self::ClocksMonotonicClock),
            "wasi:cli/exit@0.2.0" => Some(Self::CliExit),
            "wasi:cli/environment@0.2.0" => Some(Self::CliEnvironment),
            "wasi:cli/stdin@0.2.0" => Some(Self::CliStdin),
            "wasi:cli/stdout@0.2.0" => Some(Self::CliStdout),
            "wasi:cli/stderr@0.2.0" => Some(Self::CliStderr),
            "wasi:filesystem/types@0.2.0" => Some(Self::FilesystemTypes),
            "wasi:filesystem/preopens@0.2.0" => Some(Self::FilesystemPreopens),
            _ => None,
        }
    }

    pub fn interface_name(self) -> &'static str {
        match self {
            Self::IoError => "wasi:io/error@0.2.0",
            Self::IoPoll => "wasi:io/poll@0.2.0",
            Self::IoStreams => "wasi:io/streams@0.2.0",
            Self::ClocksWallClock => "wasi:clocks/wall-clock@0.2.0",
            Self::ClocksMonotonicClock => "wasi:clocks/monotonic-clock@0.2.0",
            Self::CliExit => "wasi:cli/exit@0.2.0",
            Self::CliEnvironment => "wasi:cli/environment@0.2.0",
            Self::CliStdin => "wasi:cli/stdin@0.2.0",
            Self::CliStdout => "wasi:cli/stdout@0.2.0",
            Self::CliStderr => "wasi:cli/stderr@0.2.0",
            Self::FilesystemTypes => "wasi:filesystem/types@0.2.0",
            Self::FilesystemPreopens => "wasi:filesystem/preopens@0.2.0",
        }
    }
}

/// Zero-allocation O(1) bitset over the 12 WASI Preview 2 interfaces.
/// Mirrors `source/subsystems/compiler/psi-to-code/targets/wasm/components/wit_and_wasi_p2.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct WasiP2InterfaceSet(u16);

impl WasiP2InterfaceSet {
    #[inline]
    pub const fn new() -> Self {
        Self(0)
    }

    #[inline]
    pub const fn bits(self) -> u16 {
        self.0
    }

    #[inline]
    pub fn insert(&mut self, iface: WasiP2Interface) -> bool {
        let mask = iface.bit();
        let was_absent = (self.0 & mask) == 0;
        self.0 |= mask;
        was_absent
    }

    #[inline]
    pub const fn contains(self, iface: WasiP2Interface) -> bool {
        (self.0 & iface.bit()) != 0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn len(self) -> usize {
        self.0.count_ones() as usize
    }
}

pub struct WasiP2InterfaceSetIter {
    remaining_mask: u16,
}

impl Iterator for WasiP2InterfaceSetIter {
    type Item = WasiP2Interface;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining_mask == 0 {
            return None;
        }
        let bit_index = self.remaining_mask.trailing_zeros() as usize;
        self.remaining_mask &= self.remaining_mask - 1;
        Some(WasiP2Interface::ALL[bit_index])
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let count = self.remaining_mask.count_ones() as usize;
        (count, Some(count))
    }
}

impl ExactSizeIterator for WasiP2InterfaceSetIter {}

impl IntoIterator for WasiP2InterfaceSet {
    type Item = WasiP2Interface;
    type IntoIter = WasiP2InterfaceSetIter;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        WasiP2InterfaceSetIter {
            remaining_mask: self.0,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoweringKind {
    /// Function has only scalar/handle parameters & results (needs no memory/realloc).
    ScalarFunc,
    /// Resource destructor: `canon resource.drop <type_idx>`.
    ResourceDrop,
    /// Function needs `memory` (and optionally `realloc` + `utf8`) in `canon lower`.
    MemoryFunc {
        needs_realloc: bool,
        needs_utf8: bool,
    },
}

#[derive(Debug, Clone)]
pub struct PlannedLoweredImport {
    pub core_import_idx: usize, // Position in the core module's import list.
    pub module: String,         // Core import module name (WASI interface or custom module).
    pub name: String,           // Core import field name.
    pub core_sig: FuncType,
    pub kind: LoweringKind,
    /// Component-level function index (or resource type index for `ResourceDrop`).
    pub target_idx: u32,
}

/// Computes the exact topological closure of WASI 0.2.0 interfaces needed
/// by `core_imports` (zero ambient interfaces!).
pub fn collect_required_interfaces(core_imports: &[Import]) -> WasiP2InterfaceSet {
    let mut set = WasiP2InterfaceSet::new();
    for imp in core_imports {
        if let Some(iface) = WasiP2Interface::from_module_name(&imp.module) {
            set.insert(iface);
        }
    }
    // Expand transitive type dependencies only for interfaces actually referenced.
    if set.contains(WasiP2Interface::CliStdin)
        || set.contains(WasiP2Interface::CliStdout)
        || set.contains(WasiP2Interface::CliStderr)
    {
        set.insert(WasiP2Interface::IoStreams);
    }
    if set.contains(WasiP2Interface::IoStreams) {
        set.insert(WasiP2Interface::IoError);
        set.insert(WasiP2Interface::IoPoll);
    }
    if set.contains(WasiP2Interface::ClocksMonotonicClock) {
        set.insert(WasiP2Interface::IoPoll);
    }
    if set.contains(WasiP2Interface::FilesystemPreopens) {
        set.insert(WasiP2Interface::FilesystemTypes);
    }
    if set.contains(WasiP2Interface::FilesystemTypes) {
        set.insert(WasiP2Interface::IoStreams);
        set.insert(WasiP2Interface::IoError);
        set.insert(WasiP2Interface::IoPoll);
        set.insert(WasiP2Interface::ClocksWallClock);
    }
    set
}

// Tracks component-level indices assigned during `emit_component_imports` so downstream WASI
// interfaces can alias outer resource/record types and `component/mod.rs` can wire `canon lower`.
#[derive(Default)]
pub struct WasiP2Registry {
    pub instance_by_iface: [Option<u32>; WasiP2Interface::COUNT],
    pub types_by_name: FlatMap<(WasiP2Interface, &'static str), u32>,
    pub funcs_by_iface: [FlatMap<String, u32>; WasiP2Interface::COUNT],
    /// Custom non-WASI component imports (from explicit `Build::bind_native`).
    pub custom_funcs: FlatMap<String, FlatMap<String, u32>>,
}

struct UsedFuncsByInterface<'a> {
    slots: [FlatSet<&'a str>; WasiP2Interface::COUNT],
}

impl<'a> UsedFuncsByInterface<'a> {
    fn new() -> Self {
        Self {
            slots: std::array::from_fn(|_| FlatSet::new()),
        }
    }

    #[inline]
    fn insert(&mut self, iface: WasiP2Interface, name: &'a str) {
        self.slots[iface.index()].insert(name);
    }

    #[inline]
    fn get(&self, iface: WasiP2Interface) -> &FlatSet<&'a str> {
        &self.slots[iface.index()]
    }

    #[inline]
    fn contains(&self, iface: WasiP2Interface, name: &str) -> bool {
        self.slots[iface.index()].contains(name)
    }
}

/// Emits ONLY the required WASI 0.2.0 interface imports (and any explicit
/// custom `WasmImport`s) into `builder` and records the component-level func/type
/// indices for `canon lower` / `resource.drop`.
pub fn emit_component_imports(
    builder: &mut ComponentBuilder,
    core_imports: &[Import],
    core_types: &[FuncType],
) -> Result<Vec<PlannedLoweredImport>, String> {
    let required = collect_required_interfaces(core_imports);
    let mut used_funcs_by_iface = UsedFuncsByInterface::new();
    let mut custom_by_module: FlatMap<&str, Vec<(&str, &FuncType)>> = FlatMap::new();

    for imp in core_imports {
        let crate::wasm::codec::ImportDesc::Func(tidx) = imp.desc else {
            return Err("wasm32_wasi_p2 component imports only support function imports".into());
        };
        let sig = core_types.get(tidx as usize).ok_or_else(|| {
            format!(
                "core import `{}.{}` has invalid type index",
                imp.module, imp.name
            )
        })?;
        if let Some(iface) = WasiP2Interface::from_module_name(&imp.module) {
            used_funcs_by_iface.insert(iface, imp.name.as_str());
        } else {
            custom_by_module
                .or_insert_with(imp.module.as_str(), Vec::new)
                .push((imp.name.as_str(), sig));
        }
    }

    let mut reg = WasiP2Registry::default();

    // Emit WASI 0.2.0 interfaces in strict topological dependency order.
    if required.contains(WasiP2Interface::IoError) {
        emit_io_error(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::IoPoll) {
        emit_io_poll(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::IoStreams) {
        emit_io_streams(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::ClocksWallClock) {
        emit_clocks_wall_clock(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::ClocksMonotonicClock) {
        emit_clocks_monotonic_clock(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::CliExit) {
        emit_cli_exit(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::CliEnvironment) {
        emit_cli_environment(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::CliStdin) {
        emit_cli_stdin(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::CliStdout) {
        emit_cli_stdout(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::CliStderr) {
        emit_cli_stderr(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::FilesystemTypes) {
        emit_filesystem_types(builder, &used_funcs_by_iface, &mut reg);
    }
    if required.contains(WasiP2Interface::FilesystemPreopens) {
        emit_filesystem_preopens(builder, &used_funcs_by_iface, &mut reg);
    }

    // Emit explicit custom non-WASI `WasmImport`s if any.
    for (module, funcs) in custom_by_module {
        let mut decls = Vec::with_capacity(funcs.len() * 2);
        let mut func_names = Vec::with_capacity(funcs.len());
        for (func_index, (fname, sig)) in funcs.into_iter().enumerate() {
            let params = sig
                .params
                .iter()
                .enumerate()
                .map(|(param_index, vt)| (format!("p{param_index}"), core_val_to_comp(*vt)))
                .collect();
            let result = sig.results.first().map(|vt| core_val_to_comp(*vt));
            decls.push(InstanceDecl::Type(ComponentTypeDef::Func(
                ComponentFuncType { params, result },
            )));
            decls.push(InstanceDecl::Export {
                name: ExternName::kebab(fname),
                desc: ExternDesc::Func(func_index as u32),
            });
            func_names.push(fname);
        }
        let inst_ty_idx = builder.push_type(ComponentTypeDef::Instance(decls));
        let inst_idx = builder.push_import(ComponentImportDef {
            name: ExternName::kebab(module),
            desc: ExternDesc::Instance(inst_ty_idx),
        });
        let module_funcs = reg
            .custom_funcs
            .or_insert_with(module.to_owned(), FlatMap::new);
        for fname in func_names {
            let fn_idx = builder.push_alias(ComponentAlias {
                sort: ComponentSort::Func,
                target: AliasTarget::Export {
                    instance: inst_idx,
                    name: fname.to_owned(),
                },
            });
            module_funcs.insert(fname.to_owned(), fn_idx);
        }
    }

    // Map each core import to its lowering kind and component target index.
    let mut planned = Vec::with_capacity(core_imports.len());
    for (import_index, imp) in core_imports.iter().enumerate() {
        let crate::wasm::codec::ImportDesc::Func(tidx) = imp.desc else {
            continue;
        };
        let core_sig = core_types[tidx as usize].clone();
        if let Some(iface) = WasiP2Interface::from_module_name(&imp.module) {
            if let Some(resource) = WasiResource::drop_import(iface, &imp.name) {
                let res_name = resource.export_name();
                let res_type_idx = *reg.types_by_name.get(&(iface, res_name)).ok_or_else(|| {
                    format!("missing resource type `{res_name}` on `{}`", imp.module)
                })?;
                planned.push(PlannedLoweredImport {
                    core_import_idx: import_index,
                    module: imp.module.clone(),
                    name: imp.name.clone(),
                    core_sig,
                    kind: LoweringKind::ResourceDrop,
                    target_idx: res_type_idx,
                });
            } else {
                let fn_idx = *reg.funcs_by_iface[iface.index()]
                    .get(imp.name.as_str())
                    .ok_or_else(|| {
                        format!(
                            "unsupported WASI 0.2.0 import `{}` in `{}`",
                            imp.name, imp.module
                        )
                    })?;
                let kind = wasi_lowering_kind(iface, &imp.name);
                planned.push(PlannedLoweredImport {
                    core_import_idx: import_index,
                    module: imp.module.clone(),
                    name: imp.name.clone(),
                    core_sig,
                    kind,
                    target_idx: fn_idx,
                });
            }
        } else {
            let fn_idx = *reg
                .custom_funcs
                .get(imp.module.as_str())
                .and_then(|module_funcs| module_funcs.get(imp.name.as_str()))
                .ok_or_else(|| {
                    format!(
                        "missing custom component import `{}`.`{}`",
                        imp.module, imp.name
                    )
                })?;
            planned.push(PlannedLoweredImport {
                core_import_idx: import_index,
                module: imp.module.clone(),
                name: imp.name.clone(),
                core_sig,
                kind: LoweringKind::ScalarFunc,
                target_idx: fn_idx,
            });
        }
    }

    Ok(planned)
}

fn core_val_to_comp(vt: ValType) -> ComponentValType {
    match vt {
        ValType::I32 => ComponentValType::Primitive(ComponentPrimType::S32),
        ValType::I64 => ComponentValType::Primitive(ComponentPrimType::S64),
        ValType::F32 => ComponentValType::Primitive(ComponentPrimType::F32),
        ValType::F64 => ComponentValType::Primitive(ComponentPrimType::F64),
        ValType::V128 | ValType::FuncRef | ValType::ExternRef => {
            ComponentValType::Primitive(ComponentPrimType::S32)
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum WasiResource {
    Error,
    Pollable,
    InputStream,
    OutputStream,
    Descriptor,
    DirectoryEntryStream,
}
impl WasiResource {
    fn drop_import(interface: WasiP2Interface, import: &str) -> Option<Self> {
        match (interface, import) {
            (WasiP2Interface::IoError, "[resource-drop]error") => Some(Self::Error),
            (WasiP2Interface::IoPoll, "[resource-drop]pollable") => Some(Self::Pollable),
            (WasiP2Interface::IoStreams, "[resource-drop]input-stream") => Some(Self::InputStream),
            (WasiP2Interface::IoStreams, "[resource-drop]output-stream") => {
                Some(Self::OutputStream)
            }
            (WasiP2Interface::FilesystemTypes, "[resource-drop]descriptor") => {
                Some(Self::Descriptor)
            }
            (WasiP2Interface::FilesystemTypes, "[resource-drop]directory-entry-stream") => {
                Some(Self::DirectoryEntryStream)
            }
            _ => None,
        }
    }
    fn export_name(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Pollable => "pollable",
            Self::InputStream => "input-stream",
            Self::OutputStream => "output-stream",
            Self::Descriptor => "descriptor",
            Self::DirectoryEntryStream => "directory-entry-stream",
        }
    }
}

fn wasi_lowering_kind(iface: WasiP2Interface, name: &str) -> LoweringKind {
    match (iface, name) {
        // Truly flat 0/1-result functions with NO memory pointer parameters:
        (WasiP2Interface::CliStdout, "get-stdout")
        | (WasiP2Interface::CliStderr, "get-stderr")
        | (WasiP2Interface::CliStdin, "get-stdin")
        | (WasiP2Interface::CliExit, "exit")
        | (WasiP2Interface::ClocksMonotonicClock, "now")
        | (WasiP2Interface::ClocksMonotonicClock, "resolution")
        | (WasiP2Interface::ClocksMonotonicClock, "subscribe-duration")
        | (WasiP2Interface::IoPoll, "[method]pollable.block")
        | (WasiP2Interface::IoPoll, "[method]pollable.ready") => LoweringKind::ScalarFunc,

        // Functions that return or allocate strings / lists via realloc:
        (WasiP2Interface::CliEnvironment, "get-arguments")
        | (WasiP2Interface::CliEnvironment, "get-environment")
        | (WasiP2Interface::FilesystemPreopens, "get-directories")
        | (WasiP2Interface::FilesystemTypes, "[method]descriptor.readlink-at")
        | (
            WasiP2Interface::FilesystemTypes,
            "[method]directory-entry-stream.read-directory-entry",
        ) => LoweringKind::MemoryFunc {
            needs_realloc: true,
            needs_utf8: true,
        },
        (WasiP2Interface::IoStreams, "[method]input-stream.blocking-read")
        | (WasiP2Interface::IoStreams, "[method]input-stream.read")
        | (WasiP2Interface::FilesystemTypes, "[method]descriptor.read") => {
            LoweringKind::MemoryFunc {
                needs_realloc: true,
                needs_utf8: false,
            }
        }

        // Functions that pass strings in parameters (no realloc needed for params):
        (WasiP2Interface::FilesystemTypes, "[method]descriptor.open-at")
        | (WasiP2Interface::FilesystemTypes, "[method]descriptor.stat-at")
        | (WasiP2Interface::FilesystemTypes, "[method]descriptor.create-directory-at")
        | (WasiP2Interface::FilesystemTypes, "[method]descriptor.unlink-file-at")
        | (WasiP2Interface::FilesystemTypes, "[method]descriptor.remove-directory-at")
        | (WasiP2Interface::FilesystemTypes, "[method]descriptor.rename-at")
        | (WasiP2Interface::FilesystemTypes, "[method]descriptor.symlink-at")
        | (WasiP2Interface::FilesystemTypes, "[method]descriptor.link-at") => {
            LoweringKind::MemoryFunc {
                needs_realloc: false,
                needs_utf8: true,
            }
        }

        // Functions using linear memory for retptr / list-param (no realloc/utf8):
        _ => LoweringKind::MemoryFunc {
            needs_realloc: false,
            needs_utf8: false,
        },
    }
}

// Builds a single component `Instance` type declaration while tracking its internal type index
// space (`next_type`) — inside an instance type, both `Type`, `Alias`, and exported type decls
// advance the local type index space.
struct InstBuilder {
    decls: Vec<InstanceDecl>,
    next_type: u32,
    exported_types: FlatSet<&'static str>,
    exported_funcs: FlatSet<&'static str>,
}

impl InstBuilder {
    fn new() -> Self {
        Self {
            decls: Vec::new(),
            next_type: 0,
            exported_types: FlatSet::new(),
            exported_funcs: FlatSet::new(),
        }
    }

    fn def_type(&mut self, def: ComponentTypeDef) -> u32 {
        let idx = self.next_type;
        self.next_type += 1;
        self.decls.push(InstanceDecl::Type(def));
        idx
    }

    fn export_resource(&mut self, name: &'static str) -> u32 {
        self.decls.push(InstanceDecl::Export {
            name: ExternName::kebab(name),
            desc: ExternDesc::Type(TypeBound::SubResource),
        });
        let idx = self.next_type;
        self.next_type += 1;
        self.exported_types.insert(name);
        idx
    }

    fn alias_outer_and_export_type(&mut self, name: &'static str, outer_type_idx: u32) -> u32 {
        let alias_idx = self.next_type;
        self.next_type += 1;
        self.decls.push(InstanceDecl::Alias(ComponentAlias {
            sort: ComponentSort::Type,
            target: AliasTarget::Outer {
                count: 1,
                idx: outer_type_idx,
            },
        }));
        let exp_idx = self.next_type;
        self.next_type += 1;
        self.decls.push(InstanceDecl::Export {
            name: ExternName::kebab(name),
            desc: ExternDesc::Type(TypeBound::Eq(alias_idx)),
        });
        self.exported_types.insert(name);
        exp_idx
    }

    fn export_named_type(&mut self, name: &'static str, def: ComponentTypeDef) -> u32 {
        let tidx = self.def_type(def);
        let exp_idx = self.next_type;
        self.next_type += 1;
        self.decls.push(InstanceDecl::Export {
            name: ExternName::kebab(name),
            desc: ExternDesc::Type(TypeBound::Eq(tidx)),
        });
        self.exported_types.insert(name);
        exp_idx
    }

    fn export_func(&mut self, name: &'static str, ft: ComponentFuncType) {
        let tidx = self.def_type(ComponentTypeDef::Func(ft));
        self.decls.push(InstanceDecl::Export {
            name: ExternName::kebab(name),
            desc: ExternDesc::Func(tidx),
        });
        self.exported_funcs.insert(name);
    }

    fn finish(
        self,
        builder: &mut ComponentBuilder,
        iface: WasiP2Interface,
        used_funcs: &UsedFuncsByInterface<'_>,
        reg: &mut WasiP2Registry,
    ) {
        let inst_ty = builder.push_type(ComponentTypeDef::Instance(self.decls));
        let inst_idx = builder.push_import(ComponentImportDef {
            name: ExternName::interface(iface.interface_name()),
            desc: ExternDesc::Instance(inst_ty),
        });
        reg.instance_by_iface[iface.index()] = Some(inst_idx);

        for tname in self.exported_types {
            let aliased = builder.push_alias(ComponentAlias {
                sort: ComponentSort::Type,
                target: AliasTarget::Export {
                    instance: inst_idx,
                    name: tname.to_owned(),
                },
            });
            reg.types_by_name.insert((iface, tname), aliased);
        }

        let iface_funcs = &mut reg.funcs_by_iface[iface.index()];
        for &fname in used_funcs.get(iface) {
            if self.exported_funcs.contains(fname) {
                let aliased = builder.push_alias(ComponentAlias {
                    sort: ComponentSort::Func,
                    target: AliasTarget::Export {
                        instance: inst_idx,
                        name: fname.to_owned(),
                    },
                });
                iface_funcs.insert(fname.to_owned(), aliased);
            }
        }
    }
}

fn emit_io_error(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let mut ib = InstBuilder::new();
    let _err_ty = ib.export_resource("error");
    ib.finish(builder, WasiP2Interface::IoError, used, reg);
}

fn emit_io_poll(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let mut ib = InstBuilder::new();
    let pollable = ib.export_resource("pollable");
    let borrow_pollable = ib.def_type(ComponentTypeDef::Defined(DefinedType::Borrow(pollable)));
    if used.contains(WasiP2Interface::IoPoll, "[method]pollable.ready") {
        ib.export_func(
            "[method]pollable.ready",
            ComponentFuncType {
                params: vec![("self".into(), ComponentValType::TypeIdx(borrow_pollable))],
                result: Some(ComponentValType::Primitive(ComponentPrimType::Bool)),
            },
        );
    }
    if used.contains(WasiP2Interface::IoPoll, "[method]pollable.block") {
        ib.export_func(
            "[method]pollable.block",
            ComponentFuncType {
                params: vec![("self".into(), ComponentValType::TypeIdx(borrow_pollable))],
                result: None,
            },
        );
    }
    ib.finish(builder, WasiP2Interface::IoPoll, used, reg);
}

fn emit_io_streams(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let outer_err = reg.types_by_name[&(WasiP2Interface::IoError, "error")];
    let mut ib = InstBuilder::new();
    let err_local = ib.alias_outer_and_export_type("error", outer_err);
    let own_err = ib.def_type(ComponentTypeDef::Defined(DefinedType::Own(err_local)));
    let stream_err = ib.export_named_type(
        "stream-error",
        ComponentTypeDef::Defined(DefinedType::Variant(vec![
            (
                "last-operation-failed".into(),
                Some(ComponentValType::TypeIdx(own_err)),
            ),
            ("closed".into(), None),
        ])),
    );
    let in_stream = ib.export_resource("input-stream");
    let out_stream = ib.export_resource("output-stream");

    let needed = used.get(WasiP2Interface::IoStreams);
    if needed.contains("[method]input-stream.blocking-read") {
        let borrow_in = ib.def_type(ComponentTypeDef::Defined(DefinedType::Borrow(in_stream)));
        let list_u8 = ib.def_type(ComponentTypeDef::Defined(DefinedType::List(
            ComponentValType::Primitive(ComponentPrimType::U8),
        )));
        let res_ty = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: Some(ComponentValType::TypeIdx(list_u8)),
            err: Some(ComponentValType::TypeIdx(stream_err)),
        }));
        ib.export_func(
            "[method]input-stream.blocking-read",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_in)),
                    (
                        "len".into(),
                        ComponentValType::Primitive(ComponentPrimType::U64),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_ty)),
            },
        );
    }
    if needed.contains("[method]output-stream.blocking-write-and-flush") {
        let borrow_out = ib.def_type(ComponentTypeDef::Defined(DefinedType::Borrow(out_stream)));
        let list_u8 = ib.def_type(ComponentTypeDef::Defined(DefinedType::List(
            ComponentValType::Primitive(ComponentPrimType::U8),
        )));
        let res_ty = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: None,
            err: Some(ComponentValType::TypeIdx(stream_err)),
        }));
        ib.export_func(
            "[method]output-stream.blocking-write-and-flush",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_out)),
                    ("contents".into(), ComponentValType::TypeIdx(list_u8)),
                ],
                result: Some(ComponentValType::TypeIdx(res_ty)),
            },
        );
    }
    ib.finish(builder, WasiP2Interface::IoStreams, used, reg);
}

fn emit_clocks_wall_clock(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let mut ib = InstBuilder::new();
    let datetime = ib.export_named_type(
        "datetime",
        ComponentTypeDef::Defined(DefinedType::Record(vec![
            (
                "seconds".into(),
                ComponentValType::Primitive(ComponentPrimType::U64),
            ),
            (
                "nanoseconds".into(),
                ComponentValType::Primitive(ComponentPrimType::U32),
            ),
        ])),
    );
    if used.contains(WasiP2Interface::ClocksWallClock, "now") {
        ib.export_func(
            "now",
            ComponentFuncType {
                params: Vec::new(),
                result: Some(ComponentValType::TypeIdx(datetime)),
            },
        );
    }
    ib.finish(builder, WasiP2Interface::ClocksWallClock, used, reg);
}

fn emit_clocks_monotonic_clock(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let outer_pollable = reg.types_by_name[&(WasiP2Interface::IoPoll, "pollable")];
    let mut ib = InstBuilder::new();
    let pollable_local = ib.alias_outer_and_export_type("pollable", outer_pollable);
    let instant_ty = ib.export_named_type(
        "instant",
        ComponentTypeDef::Defined(DefinedType::Primitive(ComponentPrimType::U64)),
    );
    let duration_ty = ib.export_named_type(
        "duration",
        ComponentTypeDef::Defined(DefinedType::Primitive(ComponentPrimType::U64)),
    );
    let needed = used.get(WasiP2Interface::ClocksMonotonicClock);
    if needed.contains("now") {
        ib.export_func(
            "now",
            ComponentFuncType {
                params: Vec::new(),
                result: Some(ComponentValType::TypeIdx(instant_ty)),
            },
        );
    }
    if needed.contains("resolution") {
        ib.export_func(
            "resolution",
            ComponentFuncType {
                params: Vec::new(),
                result: Some(ComponentValType::TypeIdx(duration_ty)),
            },
        );
    }
    if needed.contains("subscribe-duration") {
        let own_poll = ib.def_type(ComponentTypeDef::Defined(DefinedType::Own(pollable_local)));
        ib.export_func(
            "subscribe-duration",
            ComponentFuncType {
                params: vec![("when".into(), ComponentValType::TypeIdx(duration_ty))],
                result: Some(ComponentValType::TypeIdx(own_poll)),
            },
        );
    }
    ib.finish(builder, WasiP2Interface::ClocksMonotonicClock, used, reg);
}

fn emit_cli_exit(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let mut ib = InstBuilder::new();
    let res_ty = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
        ok: None,
        err: None,
    }));
    ib.export_func(
        "exit",
        ComponentFuncType {
            params: vec![("status".into(), ComponentValType::TypeIdx(res_ty))],
            result: None,
        },
    );
    ib.finish(builder, WasiP2Interface::CliExit, used, reg);
}

fn emit_cli_environment(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let mut ib = InstBuilder::new();
    let list_str = ib.def_type(ComponentTypeDef::Defined(DefinedType::List(
        ComponentValType::Primitive(ComponentPrimType::String),
    )));
    if used.contains(WasiP2Interface::CliEnvironment, "get-arguments") {
        ib.export_func(
            "get-arguments",
            ComponentFuncType {
                params: Vec::new(),
                result: Some(ComponentValType::TypeIdx(list_str)),
            },
        );
    }
    ib.finish(builder, WasiP2Interface::CliEnvironment, used, reg);
}

fn emit_cli_stdin(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let outer_in = reg.types_by_name[&(WasiP2Interface::IoStreams, "input-stream")];
    let mut ib = InstBuilder::new();
    let in_local = ib.alias_outer_and_export_type("input-stream", outer_in);
    let own_in = ib.def_type(ComponentTypeDef::Defined(DefinedType::Own(in_local)));
    ib.export_func(
        "get-stdin",
        ComponentFuncType {
            params: Vec::new(),
            result: Some(ComponentValType::TypeIdx(own_in)),
        },
    );
    ib.finish(builder, WasiP2Interface::CliStdin, used, reg);
}

fn emit_cli_stdout(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let outer_out = reg.types_by_name[&(WasiP2Interface::IoStreams, "output-stream")];
    let mut ib = InstBuilder::new();
    let out_local = ib.alias_outer_and_export_type("output-stream", outer_out);
    let own_out = ib.def_type(ComponentTypeDef::Defined(DefinedType::Own(out_local)));
    ib.export_func(
        "get-stdout",
        ComponentFuncType {
            params: Vec::new(),
            result: Some(ComponentValType::TypeIdx(own_out)),
        },
    );
    ib.finish(builder, WasiP2Interface::CliStdout, used, reg);
}

fn emit_cli_stderr(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let outer_out = reg.types_by_name[&(WasiP2Interface::IoStreams, "output-stream")];
    let mut ib = InstBuilder::new();
    let out_local = ib.alias_outer_and_export_type("output-stream", outer_out);
    let own_out = ib.def_type(ComponentTypeDef::Defined(DefinedType::Own(out_local)));
    ib.export_func(
        "get-stderr",
        ComponentFuncType {
            params: Vec::new(),
            result: Some(ComponentValType::TypeIdx(own_out)),
        },
    );
    ib.finish(builder, WasiP2Interface::CliStderr, used, reg);
}

fn emit_filesystem_types(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let outer_dt = reg.types_by_name[&(WasiP2Interface::ClocksWallClock, "datetime")];
    let mut ib = InstBuilder::new();
    let dt_local = ib.alias_outer_and_export_type("datetime", outer_dt);

    let filesize_ty = ib.export_named_type(
        "filesize",
        ComponentTypeDef::Defined(DefinedType::Primitive(ComponentPrimType::U64)),
    );
    let descriptor_type_ty = ib.export_named_type(
        "descriptor-type",
        ComponentTypeDef::Defined(DefinedType::Enum(vec![
            "unknown".into(),
            "block-device".into(),
            "character-device".into(),
            "directory".into(),
            "fifo".into(),
            "symbolic-link".into(),
            "regular-file".into(),
            "socket".into(),
        ])),
    );
    let descriptor_flags_ty = ib.export_named_type(
        "descriptor-flags",
        ComponentTypeDef::Defined(DefinedType::Flags(vec![
            "read".into(),
            "write".into(),
            "file-integrity-sync".into(),
            "data-integrity-sync".into(),
            "requested-write-sync".into(),
            "mutate-directory".into(),
        ])),
    );
    let path_flags_ty = ib.export_named_type(
        "path-flags",
        ComponentTypeDef::Defined(DefinedType::Flags(vec!["symlink-follow".into()])),
    );
    let open_flags_ty = ib.export_named_type(
        "open-flags",
        ComponentTypeDef::Defined(DefinedType::Flags(vec![
            "create".into(),
            "directory".into(),
            "exclusive".into(),
            "truncate".into(),
        ])),
    );
    let opt_dt = ib.def_type(ComponentTypeDef::Defined(DefinedType::Option(
        ComponentValType::TypeIdx(dt_local),
    )));
    let descriptor_stat_ty = ib.export_named_type(
        "descriptor-stat",
        ComponentTypeDef::Defined(DefinedType::Record(vec![
            ("type".into(), ComponentValType::TypeIdx(descriptor_type_ty)),
            (
                "link-count".into(),
                ComponentValType::Primitive(ComponentPrimType::U64),
            ),
            ("size".into(), ComponentValType::TypeIdx(filesize_ty)),
            (
                "data-access-timestamp".into(),
                ComponentValType::TypeIdx(opt_dt),
            ),
            (
                "data-modification-timestamp".into(),
                ComponentValType::TypeIdx(opt_dt),
            ),
            (
                "status-change-timestamp".into(),
                ComponentValType::TypeIdx(opt_dt),
            ),
        ])),
    );
    let new_timestamp_ty = ib.export_named_type(
        "new-timestamp",
        ComponentTypeDef::Defined(DefinedType::Variant(vec![
            ("no-change".into(), None),
            ("now".into(), None),
            (
                "timestamp".into(),
                Some(ComponentValType::TypeIdx(dt_local)),
            ),
        ])),
    );
    let dir_entry_ty = ib.export_named_type(
        "directory-entry",
        ComponentTypeDef::Defined(DefinedType::Record(vec![
            ("type".into(), ComponentValType::TypeIdx(descriptor_type_ty)),
            (
                "name".into(),
                ComponentValType::Primitive(ComponentPrimType::String),
            ),
        ])),
    );
    let error_code_ty = ib.export_named_type(
        "error-code",
        ComponentTypeDef::Defined(DefinedType::Enum(
            [
                "access",
                "would-block",
                "already",
                "bad-descriptor",
                "busy",
                "deadlock",
                "quota",
                "exist",
                "file-too-large",
                "illegal-byte-sequence",
                "in-progress",
                "interrupted",
                "invalid",
                "io",
                "is-directory",
                "loop",
                "too-many-links",
                "message-size",
                "name-too-long",
                "no-device",
                "no-entry",
                "no-lock",
                "insufficient-memory",
                "insufficient-space",
                "not-directory",
                "not-empty",
                "not-recoverable",
                "unsupported",
                "no-tty",
                "no-such-device",
                "overflow",
                "not-permitted",
                "pipe",
                "read-only",
                "invalid-seek",
                "text-file-busy",
                "cross-device",
            ]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        )),
    );

    let descriptor_res = ib.export_resource("descriptor");
    let dir_stream_res = ib.export_resource("directory-entry-stream");

    let borrow_desc = ib.def_type(ComponentTypeDef::Defined(DefinedType::Borrow(
        descriptor_res,
    )));
    let own_desc = ib.def_type(ComponentTypeDef::Defined(DefinedType::Own(descriptor_res)));
    let borrow_dir_stream = ib.def_type(ComponentTypeDef::Defined(DefinedType::Borrow(
        dir_stream_res,
    )));
    let own_dir_stream = ib.def_type(ComponentTypeDef::Defined(DefinedType::Own(dir_stream_res)));
    let res_unit_err = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
        ok: None,
        err: Some(ComponentValType::TypeIdx(error_code_ty)),
    }));
    let list_u8 = ib.def_type(ComponentTypeDef::Defined(DefinedType::List(
        ComponentValType::Primitive(ComponentPrimType::U8),
    )));

    let needed = used.get(WasiP2Interface::FilesystemTypes);
    let has = |name: &str| needed.contains(name);

    if has("[method]descriptor.open-at") {
        let res_desc = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: Some(ComponentValType::TypeIdx(own_desc)),
            err: Some(ComponentValType::TypeIdx(error_code_ty)),
        }));
        ib.export_func(
            "[method]descriptor.open-at",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "path-flags".into(),
                        ComponentValType::TypeIdx(path_flags_ty),
                    ),
                    (
                        "path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                    (
                        "open-flags".into(),
                        ComponentValType::TypeIdx(open_flags_ty),
                    ),
                    (
                        "flags".into(),
                        ComponentValType::TypeIdx(descriptor_flags_ty),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_desc)),
            },
        );
    }
    if has("[method]descriptor.read") {
        let tup = ib.def_type(ComponentTypeDef::Defined(DefinedType::Tuple(vec![
            ComponentValType::TypeIdx(list_u8),
            ComponentValType::Primitive(ComponentPrimType::Bool),
        ])));
        let res_read = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: Some(ComponentValType::TypeIdx(tup)),
            err: Some(ComponentValType::TypeIdx(error_code_ty)),
        }));
        ib.export_func(
            "[method]descriptor.read",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    ("length".into(), ComponentValType::TypeIdx(filesize_ty)),
                    ("offset".into(), ComponentValType::TypeIdx(filesize_ty)),
                ],
                result: Some(ComponentValType::TypeIdx(res_read)),
            },
        );
    }
    if has("[method]descriptor.write") {
        let res_write = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: Some(ComponentValType::TypeIdx(filesize_ty)),
            err: Some(ComponentValType::TypeIdx(error_code_ty)),
        }));
        ib.export_func(
            "[method]descriptor.write",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    ("buffer".into(), ComponentValType::TypeIdx(list_u8)),
                    ("offset".into(), ComponentValType::TypeIdx(filesize_ty)),
                ],
                result: Some(ComponentValType::TypeIdx(res_write)),
            },
        );
    }
    if has("[method]descriptor.stat") {
        let res_stat = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: Some(ComponentValType::TypeIdx(descriptor_stat_ty)),
            err: Some(ComponentValType::TypeIdx(error_code_ty)),
        }));
        ib.export_func(
            "[method]descriptor.stat",
            ComponentFuncType {
                params: vec![("self".into(), ComponentValType::TypeIdx(borrow_desc))],
                result: Some(ComponentValType::TypeIdx(res_stat)),
            },
        );
    }
    if has("[method]descriptor.stat-at") {
        let res_stat = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: Some(ComponentValType::TypeIdx(descriptor_stat_ty)),
            err: Some(ComponentValType::TypeIdx(error_code_ty)),
        }));
        ib.export_func(
            "[method]descriptor.stat-at",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "path-flags".into(),
                        ComponentValType::TypeIdx(path_flags_ty),
                    ),
                    (
                        "path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_stat)),
            },
        );
    }
    if has("[method]descriptor.create-directory-at") {
        ib.export_func(
            "[method]descriptor.create-directory-at",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.unlink-file-at") {
        ib.export_func(
            "[method]descriptor.unlink-file-at",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.remove-directory-at") {
        ib.export_func(
            "[method]descriptor.remove-directory-at",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.rename-at") {
        ib.export_func(
            "[method]descriptor.rename-at",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "old-path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                    (
                        "new-descriptor".into(),
                        ComponentValType::TypeIdx(borrow_desc),
                    ),
                    (
                        "new-path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.symlink-at") {
        ib.export_func(
            "[method]descriptor.symlink-at",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "old-path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                    (
                        "new-path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.readlink-at") {
        let res_str = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: Some(ComponentValType::Primitive(ComponentPrimType::String)),
            err: Some(ComponentValType::TypeIdx(error_code_ty)),
        }));
        ib.export_func(
            "[method]descriptor.readlink-at",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_str)),
            },
        );
    }
    if has("[method]descriptor.link-at") {
        ib.export_func(
            "[method]descriptor.link-at",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "old-path-flags".into(),
                        ComponentValType::TypeIdx(path_flags_ty),
                    ),
                    (
                        "old-path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                    (
                        "new-descriptor".into(),
                        ComponentValType::TypeIdx(borrow_desc),
                    ),
                    (
                        "new-path".into(),
                        ComponentValType::Primitive(ComponentPrimType::String),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.set-size") {
        ib.export_func(
            "[method]descriptor.set-size",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    ("size".into(), ComponentValType::TypeIdx(filesize_ty)),
                ],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.set-times") {
        ib.export_func(
            "[method]descriptor.set-times",
            ComponentFuncType {
                params: vec![
                    ("self".into(), ComponentValType::TypeIdx(borrow_desc)),
                    (
                        "data-access-timestamp".into(),
                        ComponentValType::TypeIdx(new_timestamp_ty),
                    ),
                    (
                        "data-modification-timestamp".into(),
                        ComponentValType::TypeIdx(new_timestamp_ty),
                    ),
                ],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.sync") {
        ib.export_func(
            "[method]descriptor.sync",
            ComponentFuncType {
                params: vec![("self".into(), ComponentValType::TypeIdx(borrow_desc))],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.sync-data") {
        ib.export_func(
            "[method]descriptor.sync-data",
            ComponentFuncType {
                params: vec![("self".into(), ComponentValType::TypeIdx(borrow_desc))],
                result: Some(ComponentValType::TypeIdx(res_unit_err)),
            },
        );
    }
    if has("[method]descriptor.read-directory") {
        let res_stream = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: Some(ComponentValType::TypeIdx(own_dir_stream)),
            err: Some(ComponentValType::TypeIdx(error_code_ty)),
        }));
        ib.export_func(
            "[method]descriptor.read-directory",
            ComponentFuncType {
                params: vec![("self".into(), ComponentValType::TypeIdx(borrow_desc))],
                result: Some(ComponentValType::TypeIdx(res_stream)),
            },
        );
    }
    if has("[method]directory-entry-stream.read-directory-entry") {
        let opt_entry = ib.def_type(ComponentTypeDef::Defined(DefinedType::Option(
            ComponentValType::TypeIdx(dir_entry_ty),
        )));
        let res_entry = ib.def_type(ComponentTypeDef::Defined(DefinedType::Result {
            ok: Some(ComponentValType::TypeIdx(opt_entry)),
            err: Some(ComponentValType::TypeIdx(error_code_ty)),
        }));
        ib.export_func(
            "[method]directory-entry-stream.read-directory-entry",
            ComponentFuncType {
                params: vec![("self".into(), ComponentValType::TypeIdx(borrow_dir_stream))],
                result: Some(ComponentValType::TypeIdx(res_entry)),
            },
        );
    }
    ib.finish(builder, WasiP2Interface::FilesystemTypes, used, reg);
}

fn emit_filesystem_preopens(
    builder: &mut ComponentBuilder,
    used: &UsedFuncsByInterface<'_>,
    reg: &mut WasiP2Registry,
) {
    let outer_desc = reg.types_by_name[&(WasiP2Interface::FilesystemTypes, "descriptor")];
    let mut ib = InstBuilder::new();
    let desc_local = ib.alias_outer_and_export_type("descriptor", outer_desc);
    let own_desc = ib.def_type(ComponentTypeDef::Defined(DefinedType::Own(desc_local)));
    let tup = ib.def_type(ComponentTypeDef::Defined(DefinedType::Tuple(vec![
        ComponentValType::TypeIdx(own_desc),
        ComponentValType::Primitive(ComponentPrimType::String),
    ])));
    let list_tup = ib.def_type(ComponentTypeDef::Defined(DefinedType::List(
        ComponentValType::TypeIdx(tup),
    )));
    ib.export_func(
        "get-directories",
        ComponentFuncType {
            params: Vec::new(),
            result: Some(ComponentValType::TypeIdx(list_tup)),
        },
    );
    ib.finish(builder, WasiP2Interface::FilesystemPreopens, used, reg);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::codec::ImportDesc;

    fn func_import(module: &str, name: &str, type_index: u32) -> Import {
        Import {
            module: module.to_owned(),
            name: name.to_owned(),
            desc: ImportDesc::Func(type_index),
        }
    }

    #[test]
    fn wasi_p2_interface_set_bitmask_order_and_transitive_closure() {
        let empty = collect_required_interfaces(&[]);
        assert!(empty.is_empty());
        assert_eq!(empty.len(), 0);
        assert_eq!(empty.into_iter().count(), 0);

        let custom_only = collect_required_interfaces(&[func_import("host:custom", "ping", 0)]);
        assert!(custom_only.is_empty());

        let stdout_closure =
            collect_required_interfaces(&[func_import("wasi:cli/stdout@0.2.0", "get-stdout", 0)]);
        assert_eq!(
            stdout_closure.into_iter().collect::<Vec<_>>(),
            vec![
                WasiP2Interface::IoError,
                WasiP2Interface::IoPoll,
                WasiP2Interface::IoStreams,
                WasiP2Interface::CliStdout,
            ]
        );

        let preopens_closure = collect_required_interfaces(&[func_import(
            "wasi:filesystem/preopens@0.2.0",
            "get-directories",
            0,
        )]);
        assert_eq!(
            preopens_closure.into_iter().collect::<Vec<_>>(),
            vec![
                WasiP2Interface::IoError,
                WasiP2Interface::IoPoll,
                WasiP2Interface::IoStreams,
                WasiP2Interface::ClocksWallClock,
                WasiP2Interface::FilesystemTypes,
                WasiP2Interface::FilesystemPreopens,
            ]
        );
    }

    #[test]
    fn resource_drop_requires_its_exact_owner_and_member() {
        let name = "[resource-drop]output-stream";
        assert_eq!(
            WasiResource::drop_import(WasiP2Interface::IoStreams, name),
            Some(WasiResource::OutputStream)
        );
        assert_eq!(
            WasiResource::drop_import(WasiP2Interface::IoError, name),
            None
        );
        assert_eq!(
            WasiResource::drop_import(
                WasiP2Interface::IoStreams,
                "[resource-drop]output-stream-extra"
            ),
            None
        );
    }

    #[test]
    fn emit_component_imports_plans_wasi_and_custom_imports() {
        let core_types = vec![
            FuncType {
                params: Vec::new(),
                results: vec![ValType::I32],
            },
            FuncType {
                params: vec![ValType::I32],
                results: Vec::new(),
            },
        ];
        let core_imports = vec![
            func_import("wasi:cli/stdout@0.2.0", "get-stdout", 0),
            func_import("wasi:io/streams@0.2.0", "[resource-drop]output-stream", 1),
            func_import("custom-env", "notify", 1),
        ];
        let mut builder = ComponentBuilder::new();
        let planned =
            emit_component_imports(&mut builder, &core_imports, &core_types).expect("plan imports");
        assert_eq!(planned.len(), 3);
        assert_eq!(planned[0].kind, LoweringKind::ScalarFunc);
        assert_eq!(planned[1].kind, LoweringKind::ResourceDrop);
        assert_eq!(planned[2].kind, LoweringKind::ScalarFunc);
    }
}
