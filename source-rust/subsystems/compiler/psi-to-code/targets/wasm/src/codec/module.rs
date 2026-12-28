// Defines the core WebAssembly module IR (`WasmModule`, `Instruction`) and encodes it to canonical `.wasm` binary bytes.

use crate::wasm::codec::leb128::{
    encode_i32, encode_i33, encode_i64, encode_name, encode_section, encode_u32, encode_u64,
};

pub const WASM_MAGIC: [u8; 4] = *b"\0asm";
pub const WASM_VERSION: [u8; 4] = [0x01, 0x00, 0x00, 0x00];

// @Volatile: numeric discriminants must match the WebAssembly binary format section IDs.
/// Canonical section IDs in standard WebAssembly module emission order.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SectionId {
    Custom = 0,
    Type = 1,
    Import = 2,
    Function = 3,
    Table = 4,
    Memory = 5,
    Global = 6,
    Export = 7,
    Start = 8,
    Element = 9,
    Code = 10,
    Data = 11,
    DataCount = 12,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValType {
    I32,
    I64,
    F32,
    F64,
    V128,
    FuncRef,
    ExternRef,
}

impl ValType {
    pub fn byte(self) -> u8 {
        match self {
            Self::I32 => 0x7F,
            Self::I64 => 0x7E,
            Self::F32 => 0x7D,
            Self::F64 => 0x7C,
            Self::V128 => 0x7B,
            Self::FuncRef => 0x70,
            Self::ExternRef => 0x6F,
        }
    }

    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x7F => Some(Self::I32),
            0x7E => Some(Self::I64),
            0x7D => Some(Self::F32),
            0x7C => Some(Self::F64),
            0x7B => Some(Self::V128),
            0x70 => Some(Self::FuncRef),
            0x6F => Some(Self::ExternRef),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefType {
    FuncRef,
    ExternRef,
}

impl RefType {
    pub fn byte(self) -> u8 {
        match self {
            Self::FuncRef => 0x70,
            Self::ExternRef => 0x6F,
        }
    }

    pub fn as_val_type(self) -> ValType {
        match self {
            Self::FuncRef => ValType::FuncRef,
            Self::ExternRef => ValType::ExternRef,
        }
    }

    pub fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0x70 => Some(Self::FuncRef),
            0x6F => Some(Self::ExternRef),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FuncType {
    pub params: Vec<ValType>,
    pub results: Vec<ValType>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockType {
    Empty,
    Val(ValType),
    TypeIdx(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    pub min: u64,          // Minimum size in pages (memory) or elements (table).
    pub max: Option<u64>,  // Optional upper bound; required by the spec when `is_shared` is true.
    pub is_memory64: bool, // Encodes flag bit `0x04` and 64-bit LEB128 bounds.
    pub is_shared: bool,   // Encodes flag bit `0x02` for Wasm Threads shared linear memory.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TableType {
    pub elem_type: RefType,
    pub limits: Limits,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemoryType {
    pub limits: Limits,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GlobalType {
    pub val_type: ValType,
    pub mutable: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImportDesc {
    Func(u32),
    Table(TableType),
    Memory(MemoryType),
    Global(GlobalType),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Import {
    pub provider: host_provider_inputs::wasm::WasmProvider,
    pub module: std::sync::Arc<str>,
    pub name: std::sync::Arc<str>,
    pub desc: ImportDesc,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExportKind {
    Func = 0,
    Table = 1,
    Memory = 2,
    Global = 3,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Export {
    pub name: std::sync::Arc<str>,
    pub kind: ExportKind,
    pub index: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstInstruction {
    I32Const(i32),
    I64Const(i64),
    F32Const(u32),
    F64Const(u64),
    GlobalGet(u32),
    RefNull(RefType),
    RefFunc(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstExpr {
    pub ops: Vec<ConstInstruction>,
}

impl ConstExpr {
    pub fn i32(value: i32) -> Self {
        Self {
            ops: vec![ConstInstruction::I32Const(value)],
        }
    }

    pub fn i64(value: i64) -> Self {
        Self {
            ops: vec![ConstInstruction::I64Const(value)],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Global {
    pub ty: GlobalType,
    pub init: ConstExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElemSegment {
    pub table_idx: u32,
    pub offset: ConstExpr,
    pub func_indices: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DataSegment {
    Active {
        mem_idx: u32,
        offset: ConstExpr,
        bytes: Vec<u8>,
    },
    Passive {
        bytes: Vec<u8>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemArg {
    pub align: u32, // Log2 alignment exponent (0 = 1-byte, 2 = 4-byte, 3 = 8-byte), NOT byte count.
    pub offset: u64, // Static byte offset added to the dynamic base address.
}

impl MemArg {
    pub fn new(align_bytes: u32, offset: u64) -> Self {
        debug_assert!(align_bytes.is_power_of_two());
        Self {
            align: align_bytes.trailing_zeros(),
            offset,
        }
    }
}

/// Core Wasm instructions emitted by the lowering pipeline.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Instruction {
    Unreachable,
    Nop,
    Block(BlockType),
    Loop(BlockType),
    If(BlockType),
    Else,
    End,
    Br(u32),
    BrIf(u32),
    BrTable {
        labels: Vec<u32>,
        default: u32,
    },
    Return,
    Call(u32),
    CallIndirect {
        type_idx: u32,
        table_idx: u32,
    },
    ReturnCall(u32),
    ReturnCallIndirect {
        type_idx: u32,
        table_idx: u32,
    },
    Drop,
    Select,
    TypedSelect(Vec<ValType>),

    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    GlobalGet(u32),
    GlobalSet(u32),

    I32Load(MemArg),
    I64Load(MemArg),
    F32Load(MemArg),
    F64Load(MemArg),
    I32Load8S(MemArg),
    I32Load8U(MemArg),
    I32Load16S(MemArg),
    I32Load16U(MemArg),
    I64Load8S(MemArg),
    I64Load8U(MemArg),
    I64Load16S(MemArg),
    I64Load16U(MemArg),
    I64Load32S(MemArg),
    I64Load32U(MemArg),

    I32Store(MemArg),
    I64Store(MemArg),
    F32Store(MemArg),
    F64Store(MemArg),
    I32Store8(MemArg),
    I32Store16(MemArg),
    I64Store8(MemArg),
    I64Store16(MemArg),
    I64Store32(MemArg),

    MemorySize(u32),
    MemoryGrow(u32),

    I32Const(i32),
    I64Const(i64),
    F32Const(u32),
    F64Const(u64),

    I32Eqz,
    I32Eq,
    I32Ne,
    I32LtS,
    I32LtU,
    I32GtS,
    I32GtU,
    I32LeS,
    I32LeU,
    I32GeS,
    I32GeU,

    I64Eqz,
    I64Eq,
    I64Ne,
    I64LtS,
    I64LtU,
    I64GtS,
    I64GtU,
    I64LeS,
    I64LeU,
    I64GeS,
    I64GeU,

    F32Eq,
    F32Ne,
    F32Lt,
    F32Gt,
    F32Le,
    F32Ge,

    F64Eq,
    F64Ne,
    F64Lt,
    F64Gt,
    F64Le,
    F64Ge,

    I32Clz,
    I32Ctz,
    I32Popcnt,
    I32Add,
    I32Sub,
    I32Mul,
    I32DivS,
    I32DivU,
    I32RemS,
    I32RemU,
    I32And,
    I32Or,
    I32Xor,
    I32Shl,
    I32ShrS,
    I32ShrU,
    I32Rotl,
    I32Rotr,

    I64Clz,
    I64Ctz,
    I64Popcnt,
    I64Add,
    I64Sub,
    I64Mul,
    I64DivS,
    I64DivU,
    I64RemS,
    I64RemU,
    I64And,
    I64Or,
    I64Xor,
    I64Shl,
    I64ShrS,
    I64ShrU,
    I64Rotl,
    I64Rotr,

    F32Abs,
    F32Neg,
    F32Ceil,
    F32Floor,
    F32Trunc,
    F32Nearest,
    F32Sqrt,
    F32Add,
    F32Sub,
    F32Mul,
    F32Div,
    F32Min,
    F32Max,
    F32Copysign,

    F64Abs,
    F64Neg,
    F64Ceil,
    F64Floor,
    F64Trunc,
    F64Nearest,
    F64Sqrt,
    F64Add,
    F64Sub,
    F64Mul,
    F64Div,
    F64Min,
    F64Max,
    F64Copysign,

    I32WrapI64,
    I32TruncF32S,
    I32TruncF32U,
    I32TruncF64S,
    I32TruncF64U,
    I64ExtendI32S,
    I64ExtendI32U,
    I64TruncF32S,
    I64TruncF32U,
    I64TruncF64S,
    I64TruncF64U,
    F32ConvertI32S,
    F32ConvertI32U,
    F32ConvertI64S,
    F32ConvertI64U,
    F32DemoteF64,
    F64ConvertI32S,
    F64ConvertI32U,
    F64ConvertI64S,
    F64ConvertI64U,
    F64PromoteF32,
    I32ReinterpretF32,
    I64ReinterpretF64,
    F32ReinterpretI32,
    F64ReinterpretI64,

    I32Extend8S,
    I32Extend16S,
    I64Extend8S,
    I64Extend16S,
    I64Extend32S,

    I32TruncSatF32S,
    I32TruncSatF32U,
    I32TruncSatF64S,
    I32TruncSatF64U,
    I64TruncSatF32S,
    I64TruncSatF32U,
    I64TruncSatF64S,
    I64TruncSatF64U,

    MemoryInit {
        data_idx: u32,
        mem_idx: u32,
    },
    DataDrop(u32),
    MemoryCopy {
        dst_mem: u32,
        src_mem: u32,
    },
    MemoryFill(u32),

    /// Extension seam for M3 SIMD (`0xFD`) and Atomics (`0xFE`) prefixed instructions.
    Prefixed {
        prefix: u8,
        subopcode: u32,
        memarg: Option<MemArg>,
        lane_or_imm: PrefixedImm,
    },
}

/// Inline immediate payload for `Instruction::Prefixed` (0 bytes, 1-byte lane/fence,
/// or 16-byte `v128.const`/`i8x16.shuffle`), avoiding per-instruction heap allocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct PrefixedImm {
    bytes: [u8; 16],
    len: u8,
}

impl PrefixedImm {
    pub const NONE: Self = Self {
        bytes: [0u8; 16],
        len: 0,
    };

    pub const fn byte(value: u8) -> Self {
        let mut bytes = [0u8; 16];
        bytes[0] = value;
        Self { bytes, len: 1 }
    }

    pub const fn bytes16(bytes: [u8; 16]) -> Self {
        Self { bytes, len: 16 }
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefinedFunction {
    pub type_idx: u32,
    pub name: Option<std::sync::Arc<str>>,
    pub locals: Vec<ValType>,
    pub body: Vec<Instruction>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CustomSection {
    pub name: std::sync::Arc<str>,
    pub payload: Vec<u8>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WasmModule {
    pub types: Vec<FuncType>,
    pub imports: Vec<Import>,
    pub functions: Vec<DefinedFunction>,
    pub tables: Vec<TableType>,
    pub memories: Vec<MemoryType>,
    pub globals: Vec<Global>,
    pub exports: Vec<Export>,
    pub start: Option<u32>,
    pub elements: Vec<ElemSegment>,
    pub data: Vec<DataSegment>,
    pub emit_name_section: bool,
    pub custom_sections: Vec<CustomSection>,
}

impl WasmModule {
    #[cfg(test)]
    pub fn intern_type(&mut self, signature: FuncType) -> u32 {
        if let Some(type_index) = self
            .types
            .iter()
            .position(|existing| existing == &signature)
        {
            return type_index as u32;
        }
        let type_index = self.types.len() as u32;
        self.types.push(signature);
        type_index
    }

    pub fn imported_func_count(&self) -> u32 {
        self.imports
            .iter()
            .filter(|imp| matches!(imp.desc, ImportDesc::Func(_)))
            .count() as u32
    }

    pub fn is_memory64(&self) -> bool {
        self.memories.iter().any(|memory| memory.limits.is_memory64)
            || self
                .imports
                .iter()
                .any(|imp| matches!(imp.desc, ImportDesc::Memory(mem) if mem.limits.is_memory64))
    }

    /// Encodes the module into canonical `.wasm` binary bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(4096);
        out.extend_from_slice(&WASM_MAGIC);
        out.extend_from_slice(&WASM_VERSION);

        let mut section_scratch = Vec::new();
        let mut body_scratch = Vec::new();

        if !self.types.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.types.len() as u32);
            for function_type in &self.types {
                section_scratch.push(0x60);
                encode_u32(&mut section_scratch, function_type.params.len() as u32);
                for parameter_type in &function_type.params {
                    section_scratch.push(parameter_type.byte());
                }
                encode_u32(&mut section_scratch, function_type.results.len() as u32);
                for result_type in &function_type.results {
                    section_scratch.push(result_type.byte());
                }
            }
            encode_section(&mut out, SectionId::Type as u8, &section_scratch);
        }

        if !self.imports.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.imports.len() as u32);
            for import_entry in &self.imports {
                encode_name(&mut section_scratch, &import_entry.module);
                encode_name(&mut section_scratch, &import_entry.name);
                match &import_entry.desc {
                    ImportDesc::Func(type_idx) => {
                        section_scratch.push(0x00);
                        encode_u32(&mut section_scratch, *type_idx);
                    }
                    ImportDesc::Table(table) => {
                        section_scratch.push(0x01);
                        encode_table_type(&mut section_scratch, table);
                    }
                    ImportDesc::Memory(mem) => {
                        section_scratch.push(0x02);
                        encode_limits(&mut section_scratch, &mem.limits);
                    }
                    ImportDesc::Global(global) => {
                        section_scratch.push(0x03);
                        encode_global_type(&mut section_scratch, global);
                    }
                }
            }
            encode_section(&mut out, SectionId::Import as u8, &section_scratch);
        }

        if !self.functions.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.functions.len() as u32);
            for function in &self.functions {
                encode_u32(&mut section_scratch, function.type_idx);
            }
            encode_section(&mut out, SectionId::Function as u8, &section_scratch);
        }

        if !self.tables.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.tables.len() as u32);
            for table in &self.tables {
                encode_table_type(&mut section_scratch, table);
            }
            encode_section(&mut out, SectionId::Table as u8, &section_scratch);
        }

        if !self.memories.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.memories.len() as u32);
            for memory in &self.memories {
                encode_limits(&mut section_scratch, &memory.limits);
            }
            encode_section(&mut out, SectionId::Memory as u8, &section_scratch);
        }

        if !self.globals.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.globals.len() as u32);
            for global in &self.globals {
                encode_global_type(&mut section_scratch, &global.ty);
                encode_const_expr(&mut section_scratch, &global.init);
            }
            encode_section(&mut out, SectionId::Global as u8, &section_scratch);
        }

        if !self.exports.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.exports.len() as u32);
            for export_entry in &self.exports {
                encode_name(&mut section_scratch, &export_entry.name);
                section_scratch.push(export_entry.kind as u8);
                encode_u32(&mut section_scratch, export_entry.index);
            }
            encode_section(&mut out, SectionId::Export as u8, &section_scratch);
        }

        if let Some(start_fn) = self.start {
            section_scratch.clear();
            encode_u32(&mut section_scratch, start_fn);
            encode_section(&mut out, SectionId::Start as u8, &section_scratch);
        }

        if !self.elements.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.elements.len() as u32);
            for element in &self.elements {
                if element.table_idx == 0 {
                    encode_u32(&mut section_scratch, 0x00);
                    encode_const_expr(&mut section_scratch, &element.offset);
                    encode_u32(&mut section_scratch, element.func_indices.len() as u32);
                    for &func_index in &element.func_indices {
                        encode_u32(&mut section_scratch, func_index);
                    }
                } else {
                    encode_u32(&mut section_scratch, 0x02);
                    encode_u32(&mut section_scratch, element.table_idx);
                    encode_const_expr(&mut section_scratch, &element.offset);
                    section_scratch.push(0x00); // elemkind funcref
                    encode_u32(&mut section_scratch, element.func_indices.len() as u32);
                    for &func_index in &element.func_indices {
                        encode_u32(&mut section_scratch, func_index);
                    }
                }
            }
            encode_section(&mut out, SectionId::Element as u8, &section_scratch);
        }

        // Bulk-memory validation requires the `DataCount` section (id 12) to appear BEFORE `Code`
        // (id 10) whenever passive segments or `memory.init`/`data.drop` instructions are present.
        let needs_datacount = self
            .data
            .iter()
            .any(|seg| matches!(seg, DataSegment::Passive { .. }))
            || self.functions.iter().any(|function| {
                function.body.iter().any(|ins| {
                    matches!(
                        ins,
                        Instruction::MemoryInit { .. } | Instruction::DataDrop(_)
                    )
                })
            });
        if needs_datacount {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.data.len() as u32);
            encode_section(&mut out, SectionId::DataCount as u8, &section_scratch);
        }

        if !self.functions.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.functions.len() as u32);
            for function in &self.functions {
                body_scratch.clear();
                encode_function_body_into(function, &mut body_scratch);
                encode_u32(&mut section_scratch, body_scratch.len() as u32);
                section_scratch.extend_from_slice(&body_scratch);
            }
            encode_section(&mut out, SectionId::Code as u8, &section_scratch);
        }

        if !self.data.is_empty() {
            section_scratch.clear();
            encode_u32(&mut section_scratch, self.data.len() as u32);
            for seg in &self.data {
                match seg {
                    DataSegment::Active {
                        mem_idx: 0,
                        offset,
                        bytes,
                    } => {
                        encode_u32(&mut section_scratch, 0x00);
                        encode_const_expr(&mut section_scratch, offset);
                        encode_u32(&mut section_scratch, bytes.len() as u32);
                        section_scratch.extend_from_slice(bytes);
                    }
                    DataSegment::Passive { bytes } => {
                        encode_u32(&mut section_scratch, 0x01);
                        encode_u32(&mut section_scratch, bytes.len() as u32);
                        section_scratch.extend_from_slice(bytes);
                    }
                    DataSegment::Active {
                        mem_idx,
                        offset,
                        bytes,
                    } => {
                        encode_u32(&mut section_scratch, 0x02);
                        encode_u32(&mut section_scratch, *mem_idx);
                        encode_const_expr(&mut section_scratch, offset);
                        encode_u32(&mut section_scratch, bytes.len() as u32);
                        section_scratch.extend_from_slice(bytes);
                    }
                }
            }
            encode_section(&mut out, SectionId::Data as u8, &section_scratch);
        }

        if self.emit_name_section {
            section_scratch.clear();
            encode_name(&mut section_scratch, "name");
            self.encode_name_custom_section_into(&mut section_scratch, &mut body_scratch);
            encode_section(&mut out, SectionId::Custom as u8, &section_scratch);
        }

        for custom in &self.custom_sections {
            let name_bytes_len = custom.name.len() as u32;
            let section_payload_len =
                uleb128_u32_len(name_bytes_len) + custom.name.len() + custom.payload.len();
            out.push(SectionId::Custom as u8);
            encode_u32(&mut out, section_payload_len as u32);
            encode_name(&mut out, &custom.name);
            out.extend_from_slice(&custom.payload);
        }

        out
    }

    fn encode_name_custom_section_into(&self, payload: &mut Vec<u8>, subsection: &mut Vec<u8>) {
        let named_count = self
            .functions
            .iter()
            .filter(|func| func.name.is_some())
            .count() as u32;
        if named_count == 0 {
            return;
        }
        let imported = self.imported_func_count();
        subsection.clear();
        encode_u32(subsection, named_count);
        for (function_index, func) in self.functions.iter().enumerate() {
            if let Some(name) = &func.name {
                encode_u32(subsection, imported + function_index as u32);
                encode_name(subsection, name);
            }
        }
        payload.push(0x01); // function names subsection
        encode_u32(payload, subsection.len() as u32);
        payload.extend_from_slice(subsection);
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

fn encode_limits(output_bytes: &mut Vec<u8>, limits: &Limits) {
    let mut flags = 0u8;
    if limits.max.is_some() {
        flags |= 0x01;
    }
    if limits.is_shared {
        flags |= 0x02;
    }
    if limits.is_memory64 {
        flags |= 0x04;
    }
    output_bytes.push(flags);
    if limits.is_memory64 {
        encode_u64(output_bytes, limits.min);
        if let Some(max) = limits.max {
            encode_u64(output_bytes, max);
        }
    } else {
        encode_u32(output_bytes, limits.min as u32);
        if let Some(max) = limits.max {
            encode_u32(output_bytes, max as u32);
        }
    }
}

fn encode_table_type(output_bytes: &mut Vec<u8>, table: &TableType) {
    output_bytes.push(table.elem_type.byte());
    encode_limits(output_bytes, &table.limits);
}

fn encode_global_type(output_bytes: &mut Vec<u8>, global: &GlobalType) {
    output_bytes.push(global.val_type.byte());
    output_bytes.push(if global.mutable { 0x01 } else { 0x00 });
}

fn encode_const_expr(output_bytes: &mut Vec<u8>, expression: &ConstExpr) {
    for instruction in &expression.ops {
        match instruction {
            ConstInstruction::I32Const(value) => {
                output_bytes.push(0x41);
                encode_i32(output_bytes, *value);
            }
            ConstInstruction::I64Const(value) => {
                output_bytes.push(0x42);
                encode_i64(output_bytes, *value);
            }
            ConstInstruction::F32Const(bits) => {
                output_bytes.push(0x43);
                output_bytes.extend_from_slice(&bits.to_le_bytes());
            }
            ConstInstruction::F64Const(bits) => {
                output_bytes.push(0x44);
                output_bytes.extend_from_slice(&bits.to_le_bytes());
            }
            ConstInstruction::GlobalGet(target_index) => {
                output_bytes.push(0x23);
                encode_u32(output_bytes, *target_index);
            }
            ConstInstruction::RefNull(rt) => {
                output_bytes.push(0xD0);
                output_bytes.push(rt.byte());
            }
            ConstInstruction::RefFunc(target_index) => {
                output_bytes.push(0xD2);
                encode_u32(output_bytes, *target_index);
            }
        }
    }
    output_bytes.push(0x0B);
}

fn encode_function_body_into(function: &DefinedFunction, output_bytes: &mut Vec<u8>) {
    let mut run_count = 0u32;
    let mut previous_val_type: Option<ValType> = None;
    for &val_type in &function.locals {
        if previous_val_type != Some(val_type) {
            run_count += 1;
            previous_val_type = Some(val_type);
        }
    }
    encode_u32(output_bytes, run_count);
    let mut local_index = 0usize;
    while local_index < function.locals.len() {
        let val_type = function.locals[local_index];
        let mut count = 1u32;
        local_index += 1;
        while local_index < function.locals.len() && function.locals[local_index] == val_type {
            count += 1;
            local_index += 1;
        }
        encode_u32(output_bytes, count);
        output_bytes.push(val_type.byte());
    }
    for instruction in &function.body {
        encode_instruction(output_bytes, instruction);
    }
    output_bytes.push(0x0B);
}

fn encode_block_type(output_bytes: &mut Vec<u8>, bt: BlockType) {
    match bt {
        BlockType::Empty => output_bytes.push(0x40),
        BlockType::Val(vt) => output_bytes.push(vt.byte()),
        BlockType::TypeIdx(type_index) => encode_i33(output_bytes, i64::from(type_index)),
    }
}

fn encode_memarg(output_bytes: &mut Vec<u8>, memarg: MemArg) {
    encode_u32(output_bytes, memarg.align);
    encode_u64(output_bytes, memarg.offset);
}

fn encode_instruction(output_bytes: &mut Vec<u8>, instruction: &Instruction) {
    match instruction {
        Instruction::Unreachable => output_bytes.push(0x00),
        Instruction::Nop => output_bytes.push(0x01),
        Instruction::Block(bt) => {
            output_bytes.push(0x02);
            encode_block_type(output_bytes, *bt);
        }
        Instruction::Loop(bt) => {
            output_bytes.push(0x03);
            encode_block_type(output_bytes, *bt);
        }
        Instruction::If(bt) => {
            output_bytes.push(0x04);
            encode_block_type(output_bytes, *bt);
        }
        Instruction::Else => output_bytes.push(0x05),
        Instruction::End => output_bytes.push(0x0B),
        Instruction::Br(depth) => {
            output_bytes.push(0x0C);
            encode_u32(output_bytes, *depth);
        }
        Instruction::BrIf(depth) => {
            output_bytes.push(0x0D);
            encode_u32(output_bytes, *depth);
        }
        Instruction::BrTable { labels, default } => {
            output_bytes.push(0x0E);
            encode_u32(output_bytes, labels.len() as u32);
            for &lbl in labels {
                encode_u32(output_bytes, lbl);
            }
            encode_u32(output_bytes, *default);
        }
        Instruction::Return => output_bytes.push(0x0F),
        Instruction::Call(target_index) => {
            output_bytes.push(0x10);
            encode_u32(output_bytes, *target_index);
        }
        Instruction::CallIndirect {
            type_idx,
            table_idx,
        } => {
            output_bytes.push(0x11);
            encode_u32(output_bytes, *type_idx);
            encode_u32(output_bytes, *table_idx);
        }
        Instruction::ReturnCall(target_index) => {
            output_bytes.push(0x12);
            encode_u32(output_bytes, *target_index);
        }
        Instruction::ReturnCallIndirect {
            type_idx,
            table_idx,
        } => {
            output_bytes.push(0x13);
            encode_u32(output_bytes, *type_idx);
            encode_u32(output_bytes, *table_idx);
        }
        Instruction::Drop => output_bytes.push(0x1A),
        Instruction::Select => output_bytes.push(0x1B),
        Instruction::TypedSelect(types) => {
            output_bytes.push(0x1C);
            encode_u32(output_bytes, types.len() as u32);
            for val_type in types {
                output_bytes.push(val_type.byte());
            }
        }
        Instruction::LocalGet(target_index) => {
            output_bytes.push(0x20);
            encode_u32(output_bytes, *target_index);
        }
        Instruction::LocalSet(target_index) => {
            output_bytes.push(0x21);
            encode_u32(output_bytes, *target_index);
        }
        Instruction::LocalTee(target_index) => {
            output_bytes.push(0x22);
            encode_u32(output_bytes, *target_index);
        }
        Instruction::GlobalGet(target_index) => {
            output_bytes.push(0x23);
            encode_u32(output_bytes, *target_index);
        }
        Instruction::GlobalSet(target_index) => {
            output_bytes.push(0x24);
            encode_u32(output_bytes, *target_index);
        }
        Instruction::I32Load(memarg) => {
            output_bytes.push(0x28);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Load(memarg) => {
            output_bytes.push(0x29);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::F32Load(memarg) => {
            output_bytes.push(0x2A);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::F64Load(memarg) => {
            output_bytes.push(0x2B);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I32Load8S(memarg) => {
            output_bytes.push(0x2C);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I32Load8U(memarg) => {
            output_bytes.push(0x2D);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I32Load16S(memarg) => {
            output_bytes.push(0x2E);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I32Load16U(memarg) => {
            output_bytes.push(0x2F);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Load8S(memarg) => {
            output_bytes.push(0x30);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Load8U(memarg) => {
            output_bytes.push(0x31);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Load16S(memarg) => {
            output_bytes.push(0x32);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Load16U(memarg) => {
            output_bytes.push(0x33);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Load32S(memarg) => {
            output_bytes.push(0x34);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Load32U(memarg) => {
            output_bytes.push(0x35);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I32Store(memarg) => {
            output_bytes.push(0x36);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Store(memarg) => {
            output_bytes.push(0x37);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::F32Store(memarg) => {
            output_bytes.push(0x38);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::F64Store(memarg) => {
            output_bytes.push(0x39);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I32Store8(memarg) => {
            output_bytes.push(0x3A);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I32Store16(memarg) => {
            output_bytes.push(0x3B);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Store8(memarg) => {
            output_bytes.push(0x3C);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Store16(memarg) => {
            output_bytes.push(0x3D);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::I64Store32(memarg) => {
            output_bytes.push(0x3E);
            encode_memarg(output_bytes, *memarg);
        }
        Instruction::MemorySize(mem) => {
            output_bytes.push(0x3F);
            encode_u32(output_bytes, *mem);
        }
        Instruction::MemoryGrow(mem) => {
            output_bytes.push(0x40);
            encode_u32(output_bytes, *mem);
        }
        Instruction::I32Const(value) => {
            output_bytes.push(0x41);
            encode_i32(output_bytes, *value);
        }
        Instruction::I64Const(value) => {
            output_bytes.push(0x42);
            encode_i64(output_bytes, *value);
        }
        Instruction::F32Const(bits) => {
            output_bytes.push(0x43);
            output_bytes.extend_from_slice(&bits.to_le_bytes());
        }
        Instruction::F64Const(bits) => {
            output_bytes.push(0x44);
            output_bytes.extend_from_slice(&bits.to_le_bytes());
        }
        Instruction::I32Eqz => output_bytes.push(0x45),
        Instruction::I32Eq => output_bytes.push(0x46),
        Instruction::I32Ne => output_bytes.push(0x47),
        Instruction::I32LtS => output_bytes.push(0x48),
        Instruction::I32LtU => output_bytes.push(0x49),
        Instruction::I32GtS => output_bytes.push(0x4A),
        Instruction::I32GtU => output_bytes.push(0x4B),
        Instruction::I32LeS => output_bytes.push(0x4C),
        Instruction::I32LeU => output_bytes.push(0x4D),
        Instruction::I32GeS => output_bytes.push(0x4E),
        Instruction::I32GeU => output_bytes.push(0x4F),

        Instruction::I64Eqz => output_bytes.push(0x50),
        Instruction::I64Eq => output_bytes.push(0x51),
        Instruction::I64Ne => output_bytes.push(0x52),
        Instruction::I64LtS => output_bytes.push(0x53),
        Instruction::I64LtU => output_bytes.push(0x54),
        Instruction::I64GtS => output_bytes.push(0x55),
        Instruction::I64GtU => output_bytes.push(0x56),
        Instruction::I64LeS => output_bytes.push(0x57),
        Instruction::I64LeU => output_bytes.push(0x58),
        Instruction::I64GeS => output_bytes.push(0x59),
        Instruction::I64GeU => output_bytes.push(0x5A),

        Instruction::F32Eq => output_bytes.push(0x5B),
        Instruction::F32Ne => output_bytes.push(0x5C),
        Instruction::F32Lt => output_bytes.push(0x5D),
        Instruction::F32Gt => output_bytes.push(0x5E),
        Instruction::F32Le => output_bytes.push(0x5F),
        Instruction::F32Ge => output_bytes.push(0x60),

        Instruction::F64Eq => output_bytes.push(0x61),
        Instruction::F64Ne => output_bytes.push(0x62),
        Instruction::F64Lt => output_bytes.push(0x63),
        Instruction::F64Gt => output_bytes.push(0x64),
        Instruction::F64Le => output_bytes.push(0x65),
        Instruction::F64Ge => output_bytes.push(0x66),

        Instruction::I32Clz => output_bytes.push(0x67),
        Instruction::I32Ctz => output_bytes.push(0x68),
        Instruction::I32Popcnt => output_bytes.push(0x69),
        Instruction::I32Add => output_bytes.push(0x6A),
        Instruction::I32Sub => output_bytes.push(0x6B),
        Instruction::I32Mul => output_bytes.push(0x6C),
        Instruction::I32DivS => output_bytes.push(0x6D),
        Instruction::I32DivU => output_bytes.push(0x6E),
        Instruction::I32RemS => output_bytes.push(0x6F),
        Instruction::I32RemU => output_bytes.push(0x70),
        Instruction::I32And => output_bytes.push(0x71),
        Instruction::I32Or => output_bytes.push(0x72),
        Instruction::I32Xor => output_bytes.push(0x73),
        Instruction::I32Shl => output_bytes.push(0x74),
        Instruction::I32ShrS => output_bytes.push(0x75),
        Instruction::I32ShrU => output_bytes.push(0x76),
        Instruction::I32Rotl => output_bytes.push(0x77),
        Instruction::I32Rotr => output_bytes.push(0x78),

        Instruction::I64Clz => output_bytes.push(0x79),
        Instruction::I64Ctz => output_bytes.push(0x7A),
        Instruction::I64Popcnt => output_bytes.push(0x7B),
        Instruction::I64Add => output_bytes.push(0x7C),
        Instruction::I64Sub => output_bytes.push(0x7D),
        Instruction::I64Mul => output_bytes.push(0x7E),
        Instruction::I64DivS => output_bytes.push(0x7F),
        Instruction::I64DivU => output_bytes.push(0x80),
        Instruction::I64RemS => output_bytes.push(0x81),
        Instruction::I64RemU => output_bytes.push(0x82),
        Instruction::I64And => output_bytes.push(0x83),
        Instruction::I64Or => output_bytes.push(0x84),
        Instruction::I64Xor => output_bytes.push(0x85),
        Instruction::I64Shl => output_bytes.push(0x86),
        Instruction::I64ShrS => output_bytes.push(0x87),
        Instruction::I64ShrU => output_bytes.push(0x88),
        Instruction::I64Rotl => output_bytes.push(0x89),
        Instruction::I64Rotr => output_bytes.push(0x8A),

        Instruction::F32Abs => output_bytes.push(0x8B),
        Instruction::F32Neg => output_bytes.push(0x8C),
        Instruction::F32Ceil => output_bytes.push(0x8D),
        Instruction::F32Floor => output_bytes.push(0x8E),
        Instruction::F32Trunc => output_bytes.push(0x8F),
        Instruction::F32Nearest => output_bytes.push(0x90),
        Instruction::F32Sqrt => output_bytes.push(0x91),
        Instruction::F32Add => output_bytes.push(0x92),
        Instruction::F32Sub => output_bytes.push(0x93),
        Instruction::F32Mul => output_bytes.push(0x94),
        Instruction::F32Div => output_bytes.push(0x95),
        Instruction::F32Min => output_bytes.push(0x96),
        Instruction::F32Max => output_bytes.push(0x97),
        Instruction::F32Copysign => output_bytes.push(0x98),

        Instruction::F64Abs => output_bytes.push(0x99),
        Instruction::F64Neg => output_bytes.push(0x9A),
        Instruction::F64Ceil => output_bytes.push(0x9B),
        Instruction::F64Floor => output_bytes.push(0x9C),
        Instruction::F64Trunc => output_bytes.push(0x9D),
        Instruction::F64Nearest => output_bytes.push(0x9E),
        Instruction::F64Sqrt => output_bytes.push(0x9F),
        Instruction::F64Add => output_bytes.push(0xA0),
        Instruction::F64Sub => output_bytes.push(0xA1),
        Instruction::F64Mul => output_bytes.push(0xA2),
        Instruction::F64Div => output_bytes.push(0xA3),
        Instruction::F64Min => output_bytes.push(0xA4),
        Instruction::F64Max => output_bytes.push(0xA5),
        Instruction::F64Copysign => output_bytes.push(0xA6),

        Instruction::I32WrapI64 => output_bytes.push(0xA7),
        Instruction::I32TruncF32S => output_bytes.push(0xA8),
        Instruction::I32TruncF32U => output_bytes.push(0xA9),
        Instruction::I32TruncF64S => output_bytes.push(0xAA),
        Instruction::I32TruncF64U => output_bytes.push(0xAB),
        Instruction::I64ExtendI32S => output_bytes.push(0xAC),
        Instruction::I64ExtendI32U => output_bytes.push(0xAD),
        Instruction::I64TruncF32S => output_bytes.push(0xAE),
        Instruction::I64TruncF32U => output_bytes.push(0xAF),
        Instruction::I64TruncF64S => output_bytes.push(0xB0),
        Instruction::I64TruncF64U => output_bytes.push(0xB1),
        Instruction::F32ConvertI32S => output_bytes.push(0xB2),
        Instruction::F32ConvertI32U => output_bytes.push(0xB3),
        Instruction::F32ConvertI64S => output_bytes.push(0xB4),
        Instruction::F32ConvertI64U => output_bytes.push(0xB5),
        Instruction::F32DemoteF64 => output_bytes.push(0xB6),
        Instruction::F64ConvertI32S => output_bytes.push(0xB7),
        Instruction::F64ConvertI32U => output_bytes.push(0xB8),
        Instruction::F64ConvertI64S => output_bytes.push(0xB9),
        Instruction::F64ConvertI64U => output_bytes.push(0xBA),
        Instruction::F64PromoteF32 => output_bytes.push(0xBB),
        Instruction::I32ReinterpretF32 => output_bytes.push(0xBC),
        Instruction::I64ReinterpretF64 => output_bytes.push(0xBD),
        Instruction::F32ReinterpretI32 => output_bytes.push(0xBE),
        Instruction::F64ReinterpretI64 => output_bytes.push(0xBF),

        Instruction::I32Extend8S => output_bytes.push(0xC0),
        Instruction::I32Extend16S => output_bytes.push(0xC1),
        Instruction::I64Extend8S => output_bytes.push(0xC2),
        Instruction::I64Extend16S => output_bytes.push(0xC3),
        Instruction::I64Extend32S => output_bytes.push(0xC4),

        Instruction::I32TruncSatF32S => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 0);
        }
        Instruction::I32TruncSatF32U => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 1);
        }
        Instruction::I32TruncSatF64S => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 2);
        }
        Instruction::I32TruncSatF64U => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 3);
        }
        Instruction::I64TruncSatF32S => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 4);
        }
        Instruction::I64TruncSatF32U => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 5);
        }
        Instruction::I64TruncSatF64S => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 6);
        }
        Instruction::I64TruncSatF64U => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 7);
        }
        Instruction::MemoryInit { data_idx, mem_idx } => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 8);
            encode_u32(output_bytes, *data_idx);
            encode_u32(output_bytes, *mem_idx);
        }
        Instruction::DataDrop(data_idx) => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 9);
            encode_u32(output_bytes, *data_idx);
        }
        Instruction::MemoryCopy { dst_mem, src_mem } => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 10);
            encode_u32(output_bytes, *dst_mem);
            encode_u32(output_bytes, *src_mem);
        }
        Instruction::MemoryFill(mem_idx) => {
            output_bytes.push(0xFC);
            encode_u32(output_bytes, 11);
            encode_u32(output_bytes, *mem_idx);
        }
        Instruction::Prefixed {
            prefix,
            subopcode,
            memarg,
            lane_or_imm,
        } => {
            output_bytes.push(*prefix);
            encode_u32(output_bytes, *subopcode);
            if let Some(memarg_value) = memarg {
                encode_memarg(output_bytes, *memarg_value);
            }
            if !lane_or_imm.is_empty() {
                output_bytes.extend_from_slice(lane_or_imm.as_slice());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::validate::validator::{
        ExpectedWasmImport, ValidationContract, validate_wasm_binary,
    };

    #[test]
    fn wasm_module_encode_roundtrips_sections_locals_names_and_custom_sections() {
        let mut module = WasmModule::default();
        let import_signature = module.intern_type(FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I32],
        });
        let main_signature = module.intern_type(FuncType {
            params: vec![ValType::I32, ValType::I64],
            results: vec![ValType::I32],
        });
        assert_eq!(
            module.intern_type(FuncType {
                params: vec![ValType::I32],
                results: vec![ValType::I32],
            }),
            import_signature
        );

        module.imports.push(Import {
            provider: Default::default(),
            module: std::sync::Arc::from("env"),
            name: std::sync::Arc::from("helper"),
            desc: ImportDesc::Func(import_signature),
        });
        module.memories.push(MemoryType {
            limits: Limits {
                min: 1,
                max: Some(4),
                is_memory64: false,
                is_shared: false,
            },
        });
        module.globals.push(Global {
            ty: GlobalType {
                val_type: ValType::I32,
                mutable: true,
            },
            init: ConstExpr::i32(65536),
        });
        module.functions.push(DefinedFunction {
            type_idx: main_signature,
            name: Some(std::sync::Arc::from("compute")),
            locals: vec![
                ValType::I32,
                ValType::I32,
                ValType::I64,
                ValType::I32,
                ValType::I32,
                ValType::I32,
            ],
            body: vec![
                Instruction::LocalGet(0),
                Instruction::Call(0),
                Instruction::LocalSet(2),
                Instruction::LocalGet(2),
            ],
        });
        module.functions.push(DefinedFunction {
            type_idx: import_signature,
            name: None,
            locals: Vec::new(),
            body: vec![Instruction::LocalGet(0)],
        });
        module.exports.push(Export {
            name: std::sync::Arc::from("compute"),
            kind: ExportKind::Func,
            index: 1,
        });
        module.data.push(DataSegment::Passive {
            bytes: vec![0xDE, 0xAD, 0xBE, 0xEF],
        });
        module.emit_name_section = true;
        module.custom_sections.push(CustomSection {
            name: std::sync::Arc::from("producers"),
            payload: vec![1, 2, 3, 4, 5],
        });

        let encoded = module.encode();
        assert_eq!(&encoded[0..4], &WASM_MAGIC);
        assert_eq!(&encoded[4..8], &WASM_VERSION);

        let contract = ValidationContract {
            expect_memory64: false,
            expected_imports: vec![ExpectedWasmImport {
                module: std::sync::Arc::from("env"),
                name: std::sync::Arc::from("helper"),
                params: vec![ValType::I32],
                results: vec![ValType::I32],
            }],
        };
        validate_wasm_binary(&encoded, &contract).expect("encoded wasm module must validate");

        // Verify local run-length encoding directly: [I32, I32, I64, I32, I32, I32] -> 3 runs: (2,I32), (1,I64), (3,I32).
        let mut body_buf = Vec::new();
        encode_function_body_into(&module.functions[0], &mut body_buf);
        assert_eq!(
            &body_buf[0..7],
            &[
                3,
                2,
                ValType::I32.byte(),
                1,
                ValType::I64.byte(),
                3,
                ValType::I32.byte()
            ]
        );
        assert_eq!(*body_buf.last().unwrap(), 0x0B);

        // Verify direct custom section framing ends with the exact "producers" custom section.
        let expected_custom_tail: &[u8] = &[
            SectionId::Custom as u8,
            1 + 9 + 5, // uleb(9) + "producers" + 5 payload bytes
            9,
            b'p',
            b'r',
            b'o',
            b'd',
            b'u',
            b'c',
            b'e',
            b'r',
            b's',
            1,
            2,
            3,
            4,
            5,
        ];
        assert!(encoded.ends_with(expected_custom_tail));
    }

    #[test]
    fn uleb128_u32_len_matches_encode_u32_across_boundaries() {
        for value in [
            0u32,
            1,
            127,
            128,
            16_383,
            16_384,
            2_097_151,
            2_097_152,
            u32::MAX,
        ] {
            let mut buf = Vec::new();
            encode_u32(&mut buf, value);
            assert_eq!(uleb128_u32_len(value), buf.len());
        }
    }

    #[test]
    fn prefixed_imm_encodes_simd_atomic_and_bulk_memory_without_alloc() {
        use crate::wasm::atomics::{atomic_fence, data_drop_instruction, memory_init_instruction};
        use crate::wasm::simd::{
            SUBOP_I32X4_EXTRACT_LANE, i8x16_shuffle, simd_lane_op, v128_const, v128_store64_lane,
        };

        let mut buf = Vec::new();

        // v128.const: 0xFD, 0x0C, 16 immediate bytes.
        let const_bytes: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
        encode_instruction(&mut buf, &v128_const(const_bytes));
        assert_eq!(&buf[..2], &[0xFD, 0x0C]);
        assert_eq!(&buf[2..18], &const_bytes);

        // i8x16.shuffle: 0xFD, 0x0D, 16 lane indices.
        buf.clear();
        let lanes: [u8; 16] = [16, 17, 18, 19, 0, 1, 2, 3, 20, 21, 22, 23, 4, 5, 6, 7];
        encode_instruction(&mut buf, &i8x16_shuffle(lanes));
        assert_eq!(&buf[..2], &[0xFD, 0x0D]);
        assert_eq!(&buf[2..18], &lanes);

        // v128.store64_lane (offset 8, lane 1): 0xFD, 0x5B, align=0 (2^0=1), offset=8, lane=1.
        buf.clear();
        encode_instruction(&mut buf, &v128_store64_lane(8, 1));
        assert_eq!(buf, vec![0xFD, 0x5B, 0x00, 0x08, 0x01]);

        // i32x4.extract_lane 3: 0xFD, 0x1B, 0x03.
        buf.clear();
        encode_instruction(&mut buf, &simd_lane_op(SUBOP_I32X4_EXTRACT_LANE, 3));
        assert_eq!(buf, vec![0xFD, 0x1B, 0x03]);

        // atomic.fence: 0xFE, 0x03, 0x00.
        buf.clear();
        encode_instruction(&mut buf, &atomic_fence());
        assert_eq!(buf, vec![0xFE, 0x03, 0x00]);

        // memory.init 300 0 (300 = 0xAC 0x02 in ULEB128) and data.drop 300.
        buf.clear();
        encode_instruction(&mut buf, &memory_init_instruction(300));
        assert_eq!(buf, vec![0xFC, 0x08, 0xAC, 0x02, 0x00]);

        buf.clear();
        encode_instruction(&mut buf, &data_drop_instruction(300));
        assert_eq!(buf, vec![0xFC, 0x09, 0xAC, 0x02]);
    }
}
