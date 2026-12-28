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

    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::Kebab(s) => {
                output_bytes.push(0x00);
                encode_name(output_bytes, s);
            }
            Self::Interface(s) => {
                output_bytes.push(0x01);
                encode_name(output_bytes, s);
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
    pub fn encode(self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::Primitive(p) => output_bytes.push(p.byte()),
            Self::TypeIdx(idx) => encode_i64(output_bytes, i64::from(idx)),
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
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::Primitive(p) => output_bytes.push(p.byte()),
            Self::Record(fields) => {
                output_bytes.push(0x72);
                encode_u32(output_bytes, fields.len() as u32);
                for (name, ty) in fields {
                    encode_name(output_bytes, name);
                    ty.encode(output_bytes);
                }
            }
            Self::Variant(cases) => {
                output_bytes.push(0x71);
                encode_u32(output_bytes, cases.len() as u32);
                for (name, ty) in cases {
                    encode_name(output_bytes, name);
                    encode_opt_val_type(output_bytes, *ty);
                    output_bytes.push(0x00); // refines: none
                }
            }
            Self::List(elem) => {
                output_bytes.push(0x70);
                elem.encode(output_bytes);
            }
            Self::Tuple(elems) => {
                output_bytes.push(0x6f);
                encode_u32(output_bytes, elems.len() as u32);
                for ty in elems {
                    ty.encode(output_bytes);
                }
            }
            Self::Flags(names) => {
                output_bytes.push(0x6e);
                encode_u32(output_bytes, names.len() as u32);
                for name in names {
                    encode_name(output_bytes, name);
                }
            }
            Self::Enum(names) => {
                output_bytes.push(0x6d);
                encode_u32(output_bytes, names.len() as u32);
                for name in names {
                    encode_name(output_bytes, name);
                }
            }
            Self::Option(inner) => {
                output_bytes.push(0x6b);
                inner.encode(output_bytes);
            }
            Self::Result { ok, err } => {
                output_bytes.push(0x6a);
                encode_opt_val_type(output_bytes, *ok);
                encode_opt_val_type(output_bytes, *err);
            }
            Self::Own(type_idx) => {
                output_bytes.push(0x69);
                encode_u32(output_bytes, *type_idx);
            }
            Self::Borrow(type_idx) => {
                output_bytes.push(0x68);
                encode_u32(output_bytes, *type_idx);
            }
        }
    }
}

fn encode_opt_val_type(output_bytes: &mut Vec<u8>, value_type: Option<ComponentValType>) {
    match value_type {
        None => output_bytes.push(0x00),
        Some(vt) => {
            output_bytes.push(0x01);
            vt.encode(output_bytes);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComponentFuncType {
    pub params: Vec<(std::sync::Arc<str>, ComponentValType)>,
    pub result: Option<ComponentValType>,
}

impl ComponentFuncType {
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        output_bytes.push(0x40);
        encode_u32(output_bytes, self.params.len() as u32);
        for (name, value_type) in &self.params {
            encode_name(output_bytes, name);
            value_type.encode(output_bytes);
        }
        match self.result {
            Some(vt) => {
                output_bytes.push(0x00);
                vt.encode(output_bytes);
            }
            None => {
                output_bytes.push(0x01);
                output_bytes.push(0x00);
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
    pub fn encode(self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::Eq(idx) => {
                output_bytes.push(0x00);
                encode_u32(output_bytes, idx);
            }
            Self::SubResource => output_bytes.push(0x01),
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
    pub fn encode(self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::CoreModule(idx) => {
                output_bytes.push(0x00);
                output_bytes.push(0x11);
                encode_u32(output_bytes, idx);
            }
            Self::Func(idx) => {
                output_bytes.push(0x01);
                encode_u32(output_bytes, idx);
            }
            Self::Type(bound) => {
                output_bytes.push(0x03);
                bound.encode(output_bytes);
            }
            Self::Component(idx) => {
                output_bytes.push(0x04);
                encode_u32(output_bytes, idx);
            }
            Self::Instance(idx) => {
                output_bytes.push(0x05);
                encode_u32(output_bytes, idx);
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
    pub fn encode(self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::Core(c) => {
                output_bytes.push(0x00);
                output_bytes.push(c as u8);
            }
            Self::Func => output_bytes.push(0x01),
            Self::Value => output_bytes.push(0x02),
            Self::Type => output_bytes.push(0x03),
            Self::Component => output_bytes.push(0x04),
            Self::Instance => output_bytes.push(0x05),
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
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        self.sort.encode(output_bytes);
        match &self.target {
            AliasTarget::Export { instance, name } => {
                output_bytes.push(0x00);
                encode_u32(output_bytes, *instance);
                encode_name(output_bytes, name);
            }
            AliasTarget::CoreExport { instance, name } => {
                output_bytes.push(0x01);
                encode_u32(output_bytes, *instance);
                encode_name(output_bytes, name);
            }
            AliasTarget::Outer { count, idx } => {
                output_bytes.push(0x02);
                encode_u32(output_bytes, *count);
                encode_u32(output_bytes, *idx);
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
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::Type(ty) => {
                output_bytes.push(0x01);
                ty.encode(output_bytes);
            }
            Self::Alias(alias) => {
                output_bytes.push(0x02);
                alias.encode(output_bytes);
            }
            Self::Export { name, desc } => {
                output_bytes.push(0x04);
                name.encode(output_bytes);
                desc.encode(output_bytes);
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
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::Defined(d) => d.encode(output_bytes),
            Self::Func(f) => f.encode(output_bytes),
            Self::Instance(decls) => {
                output_bytes.push(0x42);
                encode_u32(output_bytes, decls.len() as u32);
                for declaration in decls {
                    declaration.encode(output_bytes);
                }
            }
            Self::Resource { dtor } => {
                output_bytes.push(0x3f);
                output_bytes.push(0x7f); // rep: i32
                match dtor {
                    None => output_bytes.push(0x00),
                    Some(fidx) => {
                        output_bytes.push(0x01);
                        encode_u32(output_bytes, *fidx);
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
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::Instantiate { module_idx, args } => {
                output_bytes.push(0x00);
                encode_u32(output_bytes, *module_idx);
                encode_u32(output_bytes, args.len() as u32);
                for (name, argument_instance_index) in args {
                    encode_name(output_bytes, name);
                    output_bytes.push(0x12); // core instance arg
                    encode_u32(output_bytes, *argument_instance_index);
                }
            }
            Self::FromExports(exports) => {
                output_bytes.push(0x01);
                encode_u32(output_bytes, exports.len() as u32);
                for (name, kind, idx) in exports {
                    encode_name(output_bytes, name);
                    output_bytes.push(*kind as u8);
                    encode_u32(output_bytes, *idx);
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
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::FromExports(exports) => {
                output_bytes.push(0x01);
                encode_u32(output_bytes, exports.len() as u32);
                for (name, sort, idx) in exports {
                    name.encode(output_bytes);
                    sort.encode(output_bytes);
                    encode_u32(output_bytes, *idx);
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
    pub fn encode(self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::StringUtf8 => output_bytes.push(0x00),
            Self::StringUtf16 => output_bytes.push(0x01),
            Self::StringLatin1Utf16 => output_bytes.push(0x02),
            Self::Memory(mem_idx) => {
                output_bytes.push(0x03);
                encode_u32(output_bytes, mem_idx);
            }
            Self::Realloc(func_idx) => {
                output_bytes.push(0x04);
                encode_u32(output_bytes, func_idx);
            }
            Self::PostReturn(func_idx) => {
                output_bytes.push(0x05);
                encode_u32(output_bytes, func_idx);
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
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        match self {
            Self::Lift {
                core_func_idx,
                opts,
                type_idx,
            } => {
                output_bytes.push(0x00);
                output_bytes.push(0x00);
                encode_u32(output_bytes, *core_func_idx);
                encode_u32(output_bytes, opts.len() as u32);
                for opt in opts {
                    opt.encode(output_bytes);
                }
                encode_u32(output_bytes, *type_idx);
            }
            Self::Lower { func_idx, opts } => {
                output_bytes.push(0x01);
                output_bytes.push(0x00);
                encode_u32(output_bytes, *func_idx);
                encode_u32(output_bytes, opts.len() as u32);
                for opt in opts {
                    opt.encode(output_bytes);
                }
            }
            Self::ResourceNew(type_idx) => {
                output_bytes.push(0x02);
                encode_u32(output_bytes, *type_idx);
            }
            Self::ResourceDrop(type_idx) => {
                output_bytes.push(0x03);
                encode_u32(output_bytes, *type_idx);
            }
            Self::ResourceRep(type_idx) => {
                output_bytes.push(0x04);
                encode_u32(output_bytes, *type_idx);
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
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        self.name.encode(output_bytes);
        self.desc.encode(output_bytes);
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
    pub fn encode(&self, output_bytes: &mut Vec<u8>) {
        self.name.encode(output_bytes);
        self.sort.encode(output_bytes);
        encode_u32(output_bytes, self.idx);
        match self.ty {
            None => output_bytes.push(0x00),
            Some(desc) => {
                output_bytes.push(0x01);
                desc.encode(output_bytes);
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct EncodedSection {
    id: u8,
    /// `Some(count)` for coalescable vector sections; `None` for raw sections (`Custom`, `CoreModule`).
    count: Option<u32>,
    start: u32,
    len: u32,
}

#[derive(Debug, Clone, Default)]
pub struct ComponentBuilder {
    // Consecutive pushes of the same counted section kind coalesce into one section header
    // backed by one flat byte buffer.
    sections: Vec<EncodedSection>,
    payload: Vec<u8>,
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

    fn push_raw_section(&mut self, id: ComponentSectionId, write: impl FnOnce(&mut Vec<u8>)) {
        let start = u32::try_from(self.payload.len()).expect("component payload fits u32");
        write(&mut self.payload);
        let len = u32::try_from(self.payload.len()).expect("component payload fits u32") - start;
        self.sections.push(EncodedSection {
            id: id as u8,
            count: None,
            start,
            len,
        });
    }

    fn push_counted_item(&mut self, id: ComponentSectionId, write_item: impl FnOnce(&mut Vec<u8>)) {
        let start = u32::try_from(self.payload.len()).expect("component payload fits u32");
        write_item(&mut self.payload);
        let added = u32::try_from(self.payload.len()).expect("component payload fits u32") - start;
        if let Some(last) = self.sections.last_mut()
            && last.id == id as u8
            && let Some(count) = &mut last.count
        {
            *count += 1;
            last.len += added;
        } else {
            self.sections.push(EncodedSection {
                id: id as u8,
                count: Some(1),
                start,
                len: added,
            });
        }
    }

    pub fn push_core_module(&mut self, bytes: Vec<u8>) -> u32 {
        let idx = self.next_core_module;
        self.next_core_module += 1;
        self.push_raw_section(ComponentSectionId::CoreModule, |buf| {
            buf.extend_from_slice(&bytes);
        });
        idx
    }

    pub fn push_type(&mut self, def: ComponentTypeDef) -> u32 {
        let idx = self.next_type;
        self.next_type += 1;
        self.push_counted_item(ComponentSectionId::ComponentType, |buf| def.encode(buf));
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
        self.push_counted_item(ComponentSectionId::Import, |buf| imp.encode(buf));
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
        self.push_counted_item(ComponentSectionId::Alias, |buf| alias.encode(buf));
        idx
    }

    pub fn push_core_instance(&mut self, instance: CoreInstanceDef) -> u32 {
        let idx = self.next_core_instance;
        self.next_core_instance += 1;
        self.push_counted_item(ComponentSectionId::CoreInstance, |buf| instance.encode(buf));
        idx
    }

    pub fn push_component_instance(&mut self, instance: ComponentInstanceDef) -> u32 {
        let idx = self.next_instance;
        self.next_instance += 1;
        self.push_counted_item(ComponentSectionId::ComponentInstance, |buf| {
            instance.encode(buf);
        });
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
        self.push_counted_item(ComponentSectionId::Canonical, |buf| canon.encode(buf));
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
        self.push_counted_item(ComponentSectionId::Export, |buf| exp.encode(buf));
        idx
    }

    pub fn push_custom(&mut self, name: impl Into<std::sync::Arc<str>>, payload: Vec<u8>) {
        let name: std::sync::Arc<str> = name.into();
        self.push_raw_section(ComponentSectionId::Custom, |buf| {
            encode_name(buf, &name);
            buf.extend_from_slice(&payload);
        });
    }

    pub fn encode(&self) -> Vec<u8> {
        let estimated = COMPONENT_MAGIC.len()
            + COMPONENT_VERSION.len()
            + self.payload.len()
            + self.sections.len() * 12;
        let mut out = Vec::with_capacity(estimated.max(4096));
        out.extend_from_slice(&COMPONENT_MAGIC);
        out.extend_from_slice(&COMPONENT_VERSION);

        for sec in &self.sections {
            let slice = &self.payload[sec.start as usize..(sec.start + sec.len) as usize];
            match sec.count {
                None => encode_section(&mut out, sec.id, slice),
                Some(count) => {
                    out.push(sec.id);
                    encode_u32(&mut out, (uleb128_u32_len(count) + slice.len()) as u32);
                    encode_u32(&mut out, count);
                    out.extend_from_slice(slice);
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
        let signature = core.intern_type(FuncType {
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
            type_idx: signature,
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
        let mod_index = comp.push_core_module(core.encode());
        assert_eq!(mod_index, 0);
        let core_instance_index = comp.push_core_instance(CoreInstanceDef::Instantiate {
            module_idx: mod_index,
            args: Vec::new(),
        });
        assert_eq!(core_instance_index, 0);
        let memory_index = comp.push_alias(ComponentAlias {
            sort: ComponentSort::Core(CoreSort::Memory),
            target: AliasTarget::CoreExport {
                instance: core_instance_index,
                name: std::sync::Arc::from("memory"),
            },
        });
        let core_function_index = comp.push_alias(ComponentAlias {
            sort: ComponentSort::Core(CoreSort::Func),
            target: AliasTarget::CoreExport {
                instance: core_instance_index,
                name: std::sync::Arc::from("echo"),
            },
        });
        let comp_function_type = comp.push_type(ComponentTypeDef::Func(ComponentFuncType {
            params: vec![(
                std::sync::Arc::from("x"),
                ComponentValType::Primitive(ComponentPrimType::U32),
            )],
            result: Some(ComponentValType::Primitive(ComponentPrimType::U32)),
        }));
        let lifted_function_index = comp.push_canonical(CanonicalDef::Lift {
            core_func_idx: core_function_index,
            opts: vec![CanonOpt::Memory(memory_index)],
            type_idx: comp_function_type,
        });
        let exported_function_index = comp.push_export(ComponentExportDef {
            name: ExternName::kebab("echo"),
            sort: ComponentSort::Func,
            idx: lifted_function_index,
            ty: None,
        });
        assert_eq!(exported_function_index, 1);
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
