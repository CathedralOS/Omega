// Defines the zero-dependency WebAssembly Component Model binary IR, index-space builder, and encoder.

use crate::wasm::codec::ExportKind;
use crate::wasm::codec::leb128::{encode_i64, encode_name, encode_section, encode_u32};

pub const COMPONENT_MAGIC: [u8; 4] = *b"\0asm";
pub const COMPONENT_VERSION: [u8; 4] = [0x0d, 0x00, 0x01, 0x00];

// @Volatile: section IDs and type/sort opcode bytes throughout this file must match the
// WebAssembly Component Model binary format specification (`\0asm\x0d\x00\x01\x00`).
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComponentSectionId {
    Custom = 0,
    CoreModule = 1,
    CoreInstance = 2,
    CoreType = 3,
    Component = 4,
    ComponentInstance = 5,
    Alias = 6,
    ComponentType = 7,
    Canonical = 8,
    Start = 9,
    Import = 10,
    Export = 11,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternName {
    Kebab(std::sync::Arc<str>),
    Interface(std::sync::Arc<str>),
}

impl ExternName {
    pub fn kebab(s: impl Into<std::sync::Arc<str>>) -> Self {
        Self::Kebab(s.into())
    }

    pub fn interface(s: impl Into<std::sync::Arc<str>>) -> Self {
        Self::Interface(s.into())
    }

    pub fn as_str(&self) -> &str {
        match self {
            Self::Kebab(s) | Self::Interface(s) => s,
        }
    }

    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::Kebab(s) => {
                out.push(0x00);
                encode_name(out, s);
            }
            Self::Interface(s) => {
                out.push(0x01);
                encode_name(out, s);
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ComponentPrimType {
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
}

impl ComponentPrimType {
    pub fn byte(self) -> u8 {
        match self {
            Self::Bool => 0x7f,
            Self::S8 => 0x7e,
            Self::U8 => 0x7d,
            Self::S16 => 0x7c,
            Self::U16 => 0x7b,
            Self::S32 => 0x7a,
            Self::U32 => 0x79,
            Self::S64 => 0x78,
            Self::U64 => 0x77,
            Self::F32 => 0x76,
            Self::F64 => 0x75,
            Self::Char => 0x74,
            Self::String => 0x73,
        }
    }

    pub fn from_byte(b: u8) -> Option<Self> {
        match b {
            0x7f => Some(Self::Bool),
            0x7e => Some(Self::S8),
            0x7d => Some(Self::U8),
            0x7c => Some(Self::S16),
            0x7b => Some(Self::U16),
            0x7a => Some(Self::S32),
            0x79 => Some(Self::U32),
            0x78 => Some(Self::S64),
            0x77 => Some(Self::U64),
            0x76 => Some(Self::F32),
            0x75 => Some(Self::F64),
            0x74 => Some(Self::Char),
            0x73 => Some(Self::String),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ComponentValType {
    Primitive(ComponentPrimType),
    TypeIdx(u32),
}

impl ComponentValType {
    // Component value types share a single byte/s33 namespace: negative values (`0x7f..=0x73`)
    // are primitives, while non-negative signed LEB128 values are component type indices.
    pub fn encode(self, out: &mut Vec<u8>) {
        match self {
            Self::Primitive(p) => out.push(p.byte()),
            Self::TypeIdx(idx) => encode_i64(out, i64::from(idx)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DefinedType {
    Primitive(ComponentPrimType),
    Record(Vec<(std::sync::Arc<str>, ComponentValType)>),
    Variant(Vec<(std::sync::Arc<str>, Option<ComponentValType>)>),
    List(ComponentValType),
    Tuple(Vec<ComponentValType>),
    Flags(Vec<std::sync::Arc<str>>),
    Enum(Vec<std::sync::Arc<str>>),
    Option(ComponentValType),
    Result {
        ok: Option<ComponentValType>,
        err: Option<ComponentValType>,
    },
    Own(u32),
    Borrow(u32),
}

impl DefinedType {
    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::Primitive(p) => out.push(p.byte()),
            Self::Record(fields) => {
                out.push(0x72);
                encode_u32(out, fields.len() as u32);
                for (name, ty) in fields {
                    encode_name(out, name);
                    ty.encode(out);
                }
            }
            Self::Variant(cases) => {
                out.push(0x71);
                encode_u32(out, cases.len() as u32);
                for (name, ty) in cases {
                    encode_name(out, name);
                    encode_opt_val_type(out, *ty);
                    out.push(0x00); // refines: none
                }
            }
            Self::List(elem) => {
                out.push(0x70);
                elem.encode(out);
            }
            Self::Tuple(elems) => {
                out.push(0x6f);
                encode_u32(out, elems.len() as u32);
                for ty in elems {
                    ty.encode(out);
                }
            }
            Self::Flags(names) => {
                out.push(0x6e);
                encode_u32(out, names.len() as u32);
                for name in names {
                    encode_name(out, name);
                }
            }
            Self::Enum(names) => {
                out.push(0x6d);
                encode_u32(out, names.len() as u32);
                for name in names {
                    encode_name(out, name);
                }
            }
            Self::Option(inner) => {
                out.push(0x6b);
                inner.encode(out);
            }
            Self::Result { ok, err } => {
                out.push(0x6a);
                encode_opt_val_type(out, *ok);
                encode_opt_val_type(out, *err);
            }
            Self::Own(type_idx) => {
                out.push(0x69);
                encode_u32(out, *type_idx);
            }
            Self::Borrow(type_idx) => {
                out.push(0x68);
                encode_u32(out, *type_idx);
            }
        }
    }
}

fn encode_opt_val_type(out: &mut Vec<u8>, ty: Option<ComponentValType>) {
    match ty {
        None => out.push(0x00),
        Some(vt) => {
            out.push(0x01);
            vt.encode(out);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComponentFuncType {
    pub params: Vec<(std::sync::Arc<str>, ComponentValType)>,
    pub result: Option<ComponentValType>,
}

impl ComponentFuncType {
    pub fn encode(&self, out: &mut Vec<u8>) {
        out.push(0x40);
        encode_u32(out, self.params.len() as u32);
        for (name, ty) in &self.params {
            encode_name(out, name);
            ty.encode(out);
        }
        match self.result {
            Some(vt) => {
                out.push(0x00);
                vt.encode(out);
            }
            None => {
                out.push(0x01);
                out.push(0x00);
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeBound {
    Eq(u32),
    SubResource,
}

impl TypeBound {
    pub fn encode(self, out: &mut Vec<u8>) {
        match self {
            Self::Eq(idx) => {
                out.push(0x00);
                encode_u32(out, idx);
            }
            Self::SubResource => out.push(0x01),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternDesc {
    CoreModule(u32),
    Func(u32),
    Type(TypeBound),
    Component(u32),
    Instance(u32),
}

impl ExternDesc {
    pub fn encode(self, out: &mut Vec<u8>) {
        match self {
            Self::CoreModule(idx) => {
                out.push(0x00);
                out.push(0x11);
                encode_u32(out, idx);
            }
            Self::Func(idx) => {
                out.push(0x01);
                encode_u32(out, idx);
            }
            Self::Type(bound) => {
                out.push(0x03);
                bound.encode(out);
            }
            Self::Component(idx) => {
                out.push(0x04);
                encode_u32(out, idx);
            }
            Self::Instance(idx) => {
                out.push(0x05);
                encode_u32(out, idx);
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoreSort {
    Func = 0x00,
    Table = 0x01,
    Memory = 0x02,
    Global = 0x03,
    Type = 0x10,
    Module = 0x11,
    Instance = 0x12,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComponentSort {
    Core(CoreSort),
    Func,
    Value,
    Type,
    Component,
    Instance,
}

impl ComponentSort {
    pub fn encode(self, out: &mut Vec<u8>) {
        match self {
            Self::Core(c) => {
                out.push(0x00);
                out.push(c as u8);
            }
            Self::Func => out.push(0x01),
            Self::Value => out.push(0x02),
            Self::Type => out.push(0x03),
            Self::Component => out.push(0x04),
            Self::Instance => out.push(0x05),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComponentAlias {
    pub sort: ComponentSort,
    pub target: AliasTarget,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AliasTarget {
    Export {
        instance: u32,
        name: std::sync::Arc<str>,
    },
    CoreExport {
        instance: u32,
        name: std::sync::Arc<str>,
    },
    Outer {
        count: u32,
        idx: u32,
    },
}

impl ComponentAlias {
    pub fn encode(&self, out: &mut Vec<u8>) {
        self.sort.encode(out);
        match &self.target {
            AliasTarget::Export { instance, name } => {
                out.push(0x00);
                encode_u32(out, *instance);
                encode_name(out, name);
            }
            AliasTarget::CoreExport { instance, name } => {
                out.push(0x01);
                encode_u32(out, *instance);
                encode_name(out, name);
            }
            AliasTarget::Outer { count, idx } => {
                out.push(0x02);
                encode_u32(out, *count);
                encode_u32(out, *idx);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InstanceDecl {
    Type(ComponentTypeDef),
    Alias(ComponentAlias),
    Export { name: ExternName, desc: ExternDesc },
}

impl InstanceDecl {
    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::Type(ty) => {
                out.push(0x01);
                ty.encode(out);
            }
            Self::Alias(alias) => {
                out.push(0x02);
                alias.encode(out);
            }
            Self::Export { name, desc } => {
                out.push(0x04);
                name.encode(out);
                desc.encode(out);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComponentTypeDef {
    Defined(DefinedType),
    Func(ComponentFuncType),
    Instance(Vec<InstanceDecl>),
    Resource { dtor: Option<u32> },
}

impl ComponentTypeDef {
    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::Defined(d) => d.encode(out),
            Self::Func(f) => f.encode(out),
            Self::Instance(decls) => {
                out.push(0x42);
                encode_u32(out, decls.len() as u32);
                for decl in decls {
                    decl.encode(out);
                }
            }
            Self::Resource { dtor } => {
                out.push(0x3f);
                out.push(0x7f); // rep: i32
                match dtor {
                    None => out.push(0x00),
                    Some(fidx) => {
                        out.push(0x01);
                        encode_u32(out, *fidx);
                    }
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreInstanceDef {
    Instantiate {
        module_idx: u32,
        args: Vec<(std::sync::Arc<str>, u32)>,
    },
    FromExports(Vec<(std::sync::Arc<str>, ExportKind, u32)>),
}

impl CoreInstanceDef {
    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::Instantiate { module_idx, args } => {
                out.push(0x00);
                encode_u32(out, *module_idx);
                encode_u32(out, args.len() as u32);
                for (name, inst_idx) in args {
                    encode_name(out, name);
                    out.push(0x12); // core instance arg
                    encode_u32(out, *inst_idx);
                }
            }
            Self::FromExports(exports) => {
                out.push(0x01);
                encode_u32(out, exports.len() as u32);
                for (name, kind, idx) in exports {
                    encode_name(out, name);
                    out.push(*kind as u8);
                    encode_u32(out, *idx);
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComponentInstanceDef {
    FromExports(Vec<(ExternName, ComponentSort, u32)>),
}

impl ComponentInstanceDef {
    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::FromExports(exports) => {
                out.push(0x01);
                encode_u32(out, exports.len() as u32);
                for (name, sort, idx) in exports {
                    name.encode(out);
                    sort.encode(out);
                    encode_u32(out, *idx);
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CanonOpt {
    StringUtf8,
    StringUtf16,
    StringLatin1Utf16,
    Memory(u32),
    Realloc(u32),
    PostReturn(u32),
}

impl CanonOpt {
    pub fn encode(self, out: &mut Vec<u8>) {
        match self {
            Self::StringUtf8 => out.push(0x00),
            Self::StringUtf16 => out.push(0x01),
            Self::StringLatin1Utf16 => out.push(0x02),
            Self::Memory(mem_idx) => {
                out.push(0x03);
                encode_u32(out, mem_idx);
            }
            Self::Realloc(func_idx) => {
                out.push(0x04);
                encode_u32(out, func_idx);
            }
            Self::PostReturn(func_idx) => {
                out.push(0x05);
                encode_u32(out, func_idx);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonicalDef {
    Lift {
        core_func_idx: u32,
        opts: Vec<CanonOpt>,
        type_idx: u32,
    },
    Lower {
        func_idx: u32,
        opts: Vec<CanonOpt>,
    },
    ResourceNew(u32),
    ResourceDrop(u32),
    ResourceRep(u32),
}

impl CanonicalDef {
    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::Lift {
                core_func_idx,
                opts,
                type_idx,
            } => {
                out.push(0x00);
                out.push(0x00);
                encode_u32(out, *core_func_idx);
                encode_u32(out, opts.len() as u32);
                for opt in opts {
                    opt.encode(out);
                }
                encode_u32(out, *type_idx);
            }
            Self::Lower { func_idx, opts } => {
                out.push(0x01);
                out.push(0x00);
                encode_u32(out, *func_idx);
                encode_u32(out, opts.len() as u32);
                for opt in opts {
                    opt.encode(out);
                }
            }
            Self::ResourceNew(type_idx) => {
                out.push(0x02);
                encode_u32(out, *type_idx);
            }
            Self::ResourceDrop(type_idx) => {
                out.push(0x03);
                encode_u32(out, *type_idx);
            }
            Self::ResourceRep(type_idx) => {
                out.push(0x04);
                encode_u32(out, *type_idx);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComponentImportDef {
    pub name: ExternName,
    pub desc: ExternDesc,
}

impl ComponentImportDef {
    pub fn encode(&self, out: &mut Vec<u8>) {
        self.name.encode(out);
        self.desc.encode(out);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComponentExportDef {
    pub name: ExternName,
    pub sort: ComponentSort,
    pub idx: u32,
    pub ty: Option<ExternDesc>,
}

impl ComponentExportDef {
    pub fn encode(&self, out: &mut Vec<u8>) {
        self.name.encode(out);
        self.sort.encode(out);
        encode_u32(out, self.idx);
        match self.ty {
            None => out.push(0x00),
            Some(desc) => {
                out.push(0x01);
                desc.encode(out);
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComponentSection {
    Custom {
        name: std::sync::Arc<str>,
        payload: Vec<u8>,
    },
    CoreModule(Vec<u8>),
    CoreInstance(Vec<CoreInstanceDef>),
    CoreType(Vec<Vec<u8>>),
    ComponentInstance(Vec<ComponentInstanceDef>),
    Alias(Vec<ComponentAlias>),
    ComponentType(Vec<ComponentTypeDef>),
    Canonical(Vec<CanonicalDef>),
    Import(Vec<ComponentImportDef>),
    Export(Vec<ComponentExportDef>),
}

#[derive(Debug, Clone, Default)]
pub struct ComponentBuilder {
    sections: Vec<ComponentSection>, // Consecutive pushes of the same section kind coalesce into one section.
    // Component Model maintains separate 0-based index spaces for core and component entities;
    // every `push_*` method returns the newly assigned index in the corresponding space.
    pub next_core_module: u32,
    pub next_core_instance: u32,
    pub next_core_func: u32,
    pub next_core_table: u32,
    pub next_core_memory: u32,
    pub next_core_global: u32,
    pub next_type: u32,
    pub next_func: u32,
    pub next_instance: u32,
}

impl ComponentBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push_core_module(&mut self, bytes: Vec<u8>) -> u32 {
        let idx = self.next_core_module;
        self.next_core_module += 1;
        self.sections.push(ComponentSection::CoreModule(bytes));
        idx
    }

    pub fn push_type(&mut self, def: ComponentTypeDef) -> u32 {
        let idx = self.next_type;
        self.next_type += 1;
        if let Some(ComponentSection::ComponentType(list)) = self.sections.last_mut() {
            list.push(def);
        } else {
            self.sections
                .push(ComponentSection::ComponentType(vec![def]));
        }
        idx
    }

    pub fn push_import(&mut self, imp: ComponentImportDef) -> u32 {
        let idx = match imp.desc {
            ExternDesc::Func(_) => {
                let i = self.next_func;
                self.next_func += 1;
                i
            }
            ExternDesc::Instance(_) => {
                let i = self.next_instance;
                self.next_instance += 1;
                i
            }
            ExternDesc::Type(_) => {
                let i = self.next_type;
                self.next_type += 1;
                i
            }
            ExternDesc::CoreModule(_) => {
                let i = self.next_core_module;
                self.next_core_module += 1;
                i
            }
            ExternDesc::Component(_) => 0,
        };
        if let Some(ComponentSection::Import(list)) = self.sections.last_mut() {
            list.push(imp);
        } else {
            self.sections.push(ComponentSection::Import(vec![imp]));
        }
        idx
    }

    pub fn push_alias(&mut self, alias: ComponentAlias) -> u32 {
        let idx = match alias.sort {
            ComponentSort::Func => {
                let i = self.next_func;
                self.next_func += 1;
                i
            }
            ComponentSort::Type => {
                let i = self.next_type;
                self.next_type += 1;
                i
            }
            ComponentSort::Instance => {
                let i = self.next_instance;
                self.next_instance += 1;
                i
            }
            ComponentSort::Core(CoreSort::Func) => {
                let i = self.next_core_func;
                self.next_core_func += 1;
                i
            }
            ComponentSort::Core(CoreSort::Table) => {
                let i = self.next_core_table;
                self.next_core_table += 1;
                i
            }
            ComponentSort::Core(CoreSort::Memory) => {
                let i = self.next_core_memory;
                self.next_core_memory += 1;
                i
            }
            ComponentSort::Core(CoreSort::Global) => {
                let i = self.next_core_global;
                self.next_core_global += 1;
                i
            }
            ComponentSort::Core(CoreSort::Module) => {
                let i = self.next_core_module;
                self.next_core_module += 1;
                i
            }
            ComponentSort::Core(CoreSort::Instance) => {
                let i = self.next_core_instance;
                self.next_core_instance += 1;
                i
            }
            ComponentSort::Core(_) | ComponentSort::Value | ComponentSort::Component => 0,
        };
        if let Some(ComponentSection::Alias(list)) = self.sections.last_mut() {
            list.push(alias);
        } else {
            self.sections.push(ComponentSection::Alias(vec![alias]));
        }
        idx
    }

    pub fn push_core_instance(&mut self, inst: CoreInstanceDef) -> u32 {
        let idx = self.next_core_instance;
        self.next_core_instance += 1;
        if let Some(ComponentSection::CoreInstance(list)) = self.sections.last_mut() {
            list.push(inst);
        } else {
            self.sections
                .push(ComponentSection::CoreInstance(vec![inst]));
        }
        idx
    }

    pub fn push_component_instance(&mut self, inst: ComponentInstanceDef) -> u32 {
        let idx = self.next_instance;
        self.next_instance += 1;
        if let Some(ComponentSection::ComponentInstance(list)) = self.sections.last_mut() {
            list.push(inst);
        } else {
            self.sections
                .push(ComponentSection::ComponentInstance(vec![inst]));
        }
        idx
    }

    pub fn push_canonical(&mut self, canon: CanonicalDef) -> u32 {
        let idx = match &canon {
            CanonicalDef::Lift { .. } => {
                let i = self.next_func;
                self.next_func += 1;
                i
            }
            CanonicalDef::Lower { .. }
            | CanonicalDef::ResourceNew(_)
            | CanonicalDef::ResourceDrop(_)
            | CanonicalDef::ResourceRep(_) => {
                let i = self.next_core_func;
                self.next_core_func += 1;
                i
            }
        };
        if let Some(ComponentSection::Canonical(list)) = self.sections.last_mut() {
            list.push(canon);
        } else {
            self.sections.push(ComponentSection::Canonical(vec![canon]));
        }
        idx
    }

    pub fn push_export(&mut self, exp: ComponentExportDef) -> u32 {
        let idx = match exp.sort {
            ComponentSort::Func => {
                let i = self.next_func;
                self.next_func += 1;
                i
            }
            ComponentSort::Instance => {
                let i = self.next_instance;
                self.next_instance += 1;
                i
            }
            ComponentSort::Type => {
                let i = self.next_type;
                self.next_type += 1;
                i
            }
            ComponentSort::Core(_) | ComponentSort::Value | ComponentSort::Component => 0,
        };
        if let Some(ComponentSection::Export(list)) = self.sections.last_mut() {
            list.push(exp);
        } else {
            self.sections.push(ComponentSection::Export(vec![exp]));
        }
        idx
    }

    pub fn push_custom(&mut self, name: impl Into<std::sync::Arc<str>>, payload: Vec<u8>) {
        self.sections.push(ComponentSection::Custom {
            name: name.into(),
            payload,
        });
    }

    pub fn encode(&self) -> Vec<u8> {
        let estimated_payload: usize = self
            .sections
            .iter()
            .map(|section| match section {
                ComponentSection::CoreModule(bytes) => bytes.len() + 8,
                ComponentSection::Custom { name, payload } => name.len() + payload.len() + 16,
                ComponentSection::CoreInstance(_)
                | ComponentSection::CoreType(_)
                | ComponentSection::ComponentInstance(_)
                | ComponentSection::Alias(_)
                | ComponentSection::ComponentType(_)
                | ComponentSection::Canonical(_)
                | ComponentSection::Import(_)
                | ComponentSection::Export(_) => 64,
            })
            .sum();
        let mut out = Vec::with_capacity(estimated_payload.max(4096));
        out.extend_from_slice(&COMPONENT_MAGIC);
        out.extend_from_slice(&COMPONENT_VERSION);

        let mut section_scratch = Vec::new();

        for sec in &self.sections {
            match sec {
                ComponentSection::Custom { name, payload } => {
                    let name_len = name.len() as u32;
                    let section_payload_len =
                        uleb128_u32_len(name_len) + name.len() + payload.len();
                    out.push(ComponentSectionId::Custom as u8);
                    encode_u32(&mut out, section_payload_len as u32);
                    encode_name(&mut out, name);
                    out.extend_from_slice(payload);
                }
                ComponentSection::CoreModule(bytes) => {
                    encode_section(&mut out, ComponentSectionId::CoreModule as u8, bytes);
                }
                ComponentSection::CoreInstance(list) => {
                    section_scratch.clear();
                    encode_u32(&mut section_scratch, list.len() as u32);
                    for item in list {
                        item.encode(&mut section_scratch);
                    }
                    encode_section(
                        &mut out,
                        ComponentSectionId::CoreInstance as u8,
                        &section_scratch,
                    );
                }
                ComponentSection::CoreType(list) => {
                    section_scratch.clear();
                    encode_u32(&mut section_scratch, list.len() as u32);
                    for item in list {
                        section_scratch.extend_from_slice(item);
                    }
                    encode_section(
                        &mut out,
                        ComponentSectionId::CoreType as u8,
                        &section_scratch,
                    );
                }
                ComponentSection::ComponentInstance(list) => {
                    section_scratch.clear();
                    encode_u32(&mut section_scratch, list.len() as u32);
                    for item in list {
                        item.encode(&mut section_scratch);
                    }
                    encode_section(
                        &mut out,
                        ComponentSectionId::ComponentInstance as u8,
                        &section_scratch,
                    );
                }
                ComponentSection::Alias(list) => {
                    section_scratch.clear();
                    encode_u32(&mut section_scratch, list.len() as u32);
                    for item in list {
                        item.encode(&mut section_scratch);
                    }
                    encode_section(&mut out, ComponentSectionId::Alias as u8, &section_scratch);
                }
                ComponentSection::ComponentType(list) => {
                    section_scratch.clear();
                    encode_u32(&mut section_scratch, list.len() as u32);
                    for item in list {
                        item.encode(&mut section_scratch);
                    }
                    encode_section(
                        &mut out,
                        ComponentSectionId::ComponentType as u8,
                        &section_scratch,
                    );
                }
                ComponentSection::Canonical(list) => {
                    section_scratch.clear();
                    encode_u32(&mut section_scratch, list.len() as u32);
                    for item in list {
                        item.encode(&mut section_scratch);
                    }
                    encode_section(
                        &mut out,
                        ComponentSectionId::Canonical as u8,
                        &section_scratch,
                    );
                }
                ComponentSection::Import(list) => {
                    section_scratch.clear();
                    encode_u32(&mut section_scratch, list.len() as u32);
                    for item in list {
                        item.encode(&mut section_scratch);
                    }
                    encode_section(&mut out, ComponentSectionId::Import as u8, &section_scratch);
                }
                ComponentSection::Export(list) => {
                    section_scratch.clear();
                    encode_u32(&mut section_scratch, list.len() as u32);
                    for item in list {
                        item.encode(&mut section_scratch);
                    }
                    encode_section(&mut out, ComponentSectionId::Export as u8, &section_scratch);
                }
            }
        }
        out
    }
}

#[inline]
fn uleb128_u32_len(mut value: u32) -> usize {
    let mut byte_count = 1usize;
    while value >= 0x80 {
        value >>= 7;
        byte_count += 1;
    }
    byte_count
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::codec::{
        DefinedFunction, Export, FuncType, Instruction, Limits, MemoryType, ValType, WasmModule,
    };
    use crate::wasm::validate::component_validator::{
        ComponentValidationContract, validate_wasm_component_binary,
    };

    #[test]
    fn component_builder_encode_validates_with_core_module_lift_export_and_custom_section() {
        let mut core = WasmModule::default();
        let sig = core.intern_type(FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I32],
        });
        core.memories.push(MemoryType {
            limits: Limits {
                min: 1,
                max: None,
                is_memory64: false,
                is_shared: false,
            },
        });
        core.functions.push(DefinedFunction {
            type_idx: sig,
            name: None,
            locals: Vec::new(),
            body: vec![Instruction::LocalGet(0)],
        });
        core.exports.push(Export {
            name: std::sync::Arc::from("memory"),
            kind: ExportKind::Memory,
            index: 0,
        });
        core.exports.push(Export {
            name: std::sync::Arc::from("echo"),
            kind: ExportKind::Func,
            index: 0,
        });

        let mut comp = ComponentBuilder::new();
        let mod_idx = comp.push_core_module(core.encode());
        assert_eq!(mod_idx, 0);
        let inst_idx = comp.push_core_instance(CoreInstanceDef::Instantiate {
            module_idx: mod_idx,
            args: Vec::new(),
        });
        assert_eq!(inst_idx, 0);
        let mem_idx = comp.push_alias(ComponentAlias {
            sort: ComponentSort::Core(CoreSort::Memory),
            target: AliasTarget::CoreExport {
                instance: inst_idx,
                name: std::sync::Arc::from("memory"),
            },
        });
        let core_fn_idx = comp.push_alias(ComponentAlias {
            sort: ComponentSort::Core(CoreSort::Func),
            target: AliasTarget::CoreExport {
                instance: inst_idx,
                name: std::sync::Arc::from("echo"),
            },
        });
        let comp_fn_ty = comp.push_type(ComponentTypeDef::Func(ComponentFuncType {
            params: vec![(
                std::sync::Arc::from("x"),
                ComponentValType::Primitive(ComponentPrimType::U32),
            )],
            result: Some(ComponentValType::Primitive(ComponentPrimType::U32)),
        }));
        let lifted_fn_idx = comp.push_canonical(CanonicalDef::Lift {
            core_func_idx: core_fn_idx,
            opts: vec![CanonOpt::Memory(mem_idx)],
            type_idx: comp_fn_ty,
        });
        let exported_fn_idx = comp.push_export(ComponentExportDef {
            name: ExternName::kebab("echo"),
            sort: ComponentSort::Func,
            idx: lifted_fn_idx,
            ty: None,
        });
        assert_eq!(exported_fn_idx, 1);
        comp.push_custom("meta", vec![0xCA, 0xFE]);

        let bytes = comp.encode();
        assert_eq!(&bytes[0..4], &COMPONENT_MAGIC);
        assert_eq!(&bytes[4..8], &COMPONENT_VERSION);
        validate_wasm_component_binary(&bytes, &ComponentValidationContract::default())
            .expect("encoded component binary must validate");

        let expected_tail: &[u8] = &[
            ComponentSectionId::Custom as u8,
            1 + 4 + 2,
            4,
            b'm',
            b'e',
            b't',
            b'a',
            0xCA,
            0xFE,
        ];
        assert!(bytes.ends_with(expected_tail));
    }
}
