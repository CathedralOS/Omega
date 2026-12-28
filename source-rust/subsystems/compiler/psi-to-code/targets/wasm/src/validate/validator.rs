// Support validator in `wasm::validate` that checks core `.wasm` binary framing,
// section ordering, index bounds, structured-control stack typing, and exact imports.

use core::fmt;
use std::sync::Arc;

use crate::wasm::codec::leb128::{
    CodecError, decode_i32, decode_i33, decode_i64, decode_name, decode_u32, decode_u64,
};
use crate::wasm::codec::{
    BlockType, ExportKind, FuncType, GlobalType, Limits, MemArg, RefType, TableType, ValType,
    WASM_MAGIC, WASM_VERSION,
};

/// Import expectation derived from `AdmittedNativeProviders`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExpectedWasmImport {
    pub module: Arc<str>,
    pub name: Arc<str>,
    pub params: Vec<ValType>,
    pub results: Vec<ValType>,
}

/// Target address / feature constraints checked by the validator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidationContract {
    pub expect_memory64: bool,
    pub expected_imports: Vec<ExpectedWasmImport>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidationError {
    pub offset: usize,
    pub message: Arc<str>,
}

impl ValidationError {
    pub(crate) fn new(offset: usize, message: impl Into<Arc<str>>) -> Self {
        Self {
            offset,
            message: message.into(),
        }
    }
}

impl fmt::Display for ValidationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "wasm validation error at byte {}: {}",
            self.offset, self.message
        )
    }
}

impl std::error::Error for ValidationError {}

impl From<CodecError> for ValidationError {
    fn from(error: CodecError) -> Self {
        Self {
            offset: 0,
            message: error.to_string().into(),
        }
    }
}

/// Validates raw `.wasm` binary bytes against WebAssembly core rules and the target contract.
pub fn validate_wasm_binary(
    bytes: &[u8],
    contract: &ValidationContract,
) -> Result<(), ValidationError> {
    if bytes.len() < 8 {
        return Err(ValidationError::new(
            0,
            "wasm module shorter than 8-byte header",
        ));
    }
    if bytes[0..4] != WASM_MAGIC {
        return Err(ValidationError::new(0, "invalid wasm magic header"));
    }
    if bytes[4..8] != WASM_VERSION {
        return Err(ValidationError::new(4, "unsupported wasm binary version"));
    }

    let mut module = DecodedModule::default();
    let mut pos = 8usize;
    let mut last_non_custom_order = 0u8;
    let mut seen_non_custom = [false; 16];

    while pos < bytes.len() {
        let section_offset = pos;
        let sec_id = bytes[pos];
        pos += 1;
        let sec_len =
            decode_u32(bytes, &mut pos).map_err(|e| with_off(section_offset, e))? as usize;
        let sec_end = pos
            .checked_add(sec_len)
            .ok_or_else(|| ValidationError::new(section_offset, "section length overflow"))?;
        let section_bytes = bytes
            .get(pos..sec_end)
            .ok_or_else(|| ValidationError::new(section_offset, "section extends past EOF"))?;
        pos = sec_end;

        if sec_id == 0 {
            let mut spos = 0usize;
            let _custom_name =
                decode_name(section_bytes, &mut spos).map_err(|e| with_off(section_offset, e))?;
            continue;
        }

        let order = match sec_id {
            1..=9 => sec_id,
            12 => 10, // DataCount appears cleanly before Code (10)
            10 => 11, // Code
            11 => 12, // Data
            other => {
                return Err(ValidationError::new(
                    section_offset,
                    format!("unknown wasm section id {other}"),
                ));
            }
        };
        if seen_non_custom[sec_id as usize] {
            return Err(ValidationError::new(
                section_offset,
                format!("duplicate section id {sec_id}"),
            ));
        }
        seen_non_custom[sec_id as usize] = true;
        if order <= last_non_custom_order {
            return Err(ValidationError::new(
                section_offset,
                format!("out-of-order section id {sec_id}"),
            ));
        }
        last_non_custom_order = order;

        let mut spos = 0usize;
        match sec_id {
            1 => decode_type_section(section_bytes, &mut spos, &mut module, section_offset)?,
            2 => decode_import_section(section_bytes, &mut spos, &mut module, section_offset)?,
            3 => decode_function_section(section_bytes, &mut spos, &mut module, section_offset)?,
            4 => decode_table_section(section_bytes, &mut spos, &mut module, section_offset)?,
            5 => decode_memory_section(section_bytes, &mut spos, &mut module, section_offset)?,
            6 => decode_global_section(section_bytes, &mut spos, &mut module, section_offset)?,
            7 => decode_export_section(section_bytes, &mut spos, &module, section_offset)?,
            8 => decode_start_section(section_bytes, &mut spos, &module, section_offset)?,
            9 => decode_element_section(section_bytes, &mut spos, &module, section_offset)?,
            12 => {
                let data_count = decode_u32(section_bytes, &mut spos)
                    .map_err(|e| with_off(section_offset, e))?;
                module.data_count = Some(data_count);
            }
            10 => {
                module.code_bodies_seen = decode_and_validate_code_section(
                    section_bytes,
                    &mut spos,
                    &module,
                    contract.expect_memory64,
                    section_offset,
                )?;
            }
            11 => {
                decode_data_section(
                    section_bytes,
                    &mut spos,
                    &mut module,
                    contract.expect_memory64,
                    section_offset,
                )?;
            }
            other => {
                return Err(ValidationError::new(
                    section_offset,
                    format!("unknown wasm section id {other}"),
                ));
            }
        }
        if spos != section_bytes.len() {
            return Err(ValidationError::new(
                section_offset + spos,
                format!(
                    "trailing {} bytes in section {sec_id}",
                    section_bytes.len() - spos
                ),
            ));
        }
    }

    if pos != bytes.len() {
        return Err(ValidationError::new(
            pos,
            "trailing bytes after wasm module",
        ));
    }

    if let Some(expected_dc) = module.data_count
        && expected_dc != module.data_segments_seen
    {
        return Err(ValidationError::new(
            bytes.len(),
            format!(
                "DataCount ({expected_dc}) does not match Data section count ({})",
                module.data_segments_seen
            ),
        ));
    }

    if module.defined_func_types.len() != module.code_bodies_seen {
        return Err(ValidationError::new(
            bytes.len(),
            format!(
                "Function section count ({}) != Code section count ({})",
                module.defined_func_types.len(),
                module.code_bodies_seen
            ),
        ));
    }

    // Enforce memory64 vs wasm32 address width consistency on every memory.
    for (idx, memory) in module.memories.iter().enumerate() {
        if memory.limits.is_memory64 != contract.expect_memory64 {
            return Err(ValidationError::new(
                0,
                format!(
                    "memory {idx} memory64={} disagrees with target contract expect_memory64={}",
                    memory.limits.is_memory64, contract.expect_memory64
                ),
            ));
        }
    }

    // Enforce exact import equality against AdmittedNativeProviders (ZERO ambient imports).
    validate_exact_imports(&module, contract)?;

    Ok(())
}

#[derive(Default)]
struct DecodedModule {
    types: Vec<FuncType>,
    imported_funcs: Vec<(u32, ExpectedWasmImport)>,
    defined_func_types: Vec<u32>,
    tables: Vec<TableType>,
    memories: Vec<LimitsHolder>,
    globals: Vec<GlobalType>,
    imported_global_count: usize,
    data_count: Option<u32>,
    data_segments_seen: u32,
    code_bodies_seen: usize,
}

#[derive(Clone, Copy)]
struct LimitsHolder {
    limits: Limits,
}

impl DecodedModule {
    fn total_funcs(&self) -> usize {
        self.imported_funcs.len() + self.defined_func_types.len()
    }

    fn func_type_index(&self, function_index: u32) -> Option<u32> {
        let imported_function_index = function_index as usize;
        if imported_function_index < self.imported_funcs.len() {
            Some(self.imported_funcs[imported_function_index].0)
        } else {
            self.defined_func_types
                .get(imported_function_index - self.imported_funcs.len())
                .copied()
        }
    }

    fn func_type(&self, function_index: u32) -> Option<&FuncType> {
        let tidx = self.func_type_index(function_index)?;
        self.types.get(tidx as usize)
    }

    fn addr_val_type(&self, memory_index: u32) -> Option<ValType> {
        let m = self.memories.get(memory_index as usize)?;
        Some(if m.limits.is_memory64 {
            ValType::I64
        } else {
            ValType::I32
        })
    }
}

fn with_off(off: usize, error: CodecError) -> ValidationError {
    ValidationError::new(off, error.to_string())
}

fn read_u8(
    bytes: &[u8],
    byte_position: &mut usize,
    base_off: usize,
) -> Result<u8, ValidationError> {
    let b = *bytes
        .get(*byte_position)
        .ok_or_else(|| ValidationError::new(base_off + *byte_position, "unexpected EOF"))?;
    *byte_position += 1;
    Ok(b)
}

fn read_val_type(
    bytes: &[u8],
    byte_position: &mut usize,
    base_off: usize,
) -> Result<ValType, ValidationError> {
    let b = read_u8(bytes, byte_position, base_off)?;
    ValType::from_byte(b).ok_or_else(|| {
        ValidationError::new(
            base_off + *byte_position - 1,
            format!("invalid valtype byte 0x{b:02X}"),
        )
    })
}

fn read_limits(
    bytes: &[u8],
    byte_position: &mut usize,
    base_off: usize,
    allow_shared_or_mem64: bool,
) -> Result<Limits, ValidationError> {
    let flags = read_u8(bytes, byte_position, base_off)?;
    let max_allowed_mask = if allow_shared_or_mem64 { 0x07 } else { 0x01 };
    if (flags & !max_allowed_mask) != 0 {
        return Err(ValidationError::new(
            base_off + *byte_position - 1,
            format!("invalid limits flags 0x{flags:02X}"),
        ));
    }
    let has_max = (flags & 0x01) != 0;
    let is_shared = (flags & 0x02) != 0;
    let is_memory64 = (flags & 0x04) != 0;
    if is_shared && !has_max {
        return Err(ValidationError::new(
            base_off + *byte_position - 1,
            "shared memory requires a maximum page limit",
        ));
    }
    let (min, max) = if is_memory64 {
        let min = decode_u64(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
        let max = if has_max {
            Some(decode_u64(bytes, byte_position).map_err(|e| with_off(base_off, e))?)
        } else {
            None
        };
        (min, max)
    } else {
        let min = u64::from(decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?);
        let max = if has_max {
            Some(u64::from(
                decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?,
            ))
        } else {
            None
        };
        (min, max)
    };
    if let Some(max_val) = max
        && max_val < min
    {
        return Err(ValidationError::new(
            base_off + *byte_position,
            format!("limits min ({min}) exceeds max ({max_val})"),
        ));
    }
    Ok(Limits {
        min,
        max,
        is_memory64,
        is_shared,
    })
}

fn read_table_type(
    bytes: &[u8],
    byte_position: &mut usize,
    base_off: usize,
) -> Result<TableType, ValidationError> {
    let rt_byte = read_u8(bytes, byte_position, base_off)?;
    let elem_type = RefType::from_byte(rt_byte).ok_or_else(|| {
        ValidationError::new(
            base_off + *byte_position - 1,
            format!("invalid table reftype 0x{rt_byte:02X}"),
        )
    })?;
    let limits = read_limits(bytes, byte_position, base_off, false)?;
    Ok(TableType { elem_type, limits })
}

fn read_global_type(
    bytes: &[u8],
    byte_position: &mut usize,
    base_off: usize,
) -> Result<GlobalType, ValidationError> {
    let val_type = read_val_type(bytes, byte_position, base_off)?;
    let mut_byte = read_u8(bytes, byte_position, base_off)?;
    let mutable = match mut_byte {
        0x00 => false,
        0x01 => true,
        _ => {
            return Err(ValidationError::new(
                base_off + *byte_position - 1,
                format!("invalid global mutability 0x{mut_byte:02X}"),
            ));
        }
    };
    Ok(GlobalType { val_type, mutable })
}

fn decode_type_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &mut DecodedModule,
    base_off: usize,
) -> Result<(), ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
    // Each functype encodes at least 3 bytes (`0x60`, param_count, result_count).
    let remaining_types = bytes.len().saturating_sub(*byte_position) / 3;
    if (count as usize) > remaining_types {
        return Err(ValidationError::new(
            base_off + *byte_position,
            format!("type section count {count} exceeds remaining bytes"),
        ));
    }
    module.types.reserve(count as usize);
    for _ in 0..count {
        let tag = read_u8(bytes, byte_position, base_off)?;
        if tag != 0x60 {
            return Err(ValidationError::new(
                base_off + *byte_position - 1,
                format!("invalid functype tag 0x{tag:02X}"),
            ));
        }
        let p_cnt = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))? as usize;
        if p_cnt > bytes.len().saturating_sub(*byte_position) {
            return Err(ValidationError::new(
                base_off + *byte_position,
                format!("functype parameter count {p_cnt} exceeds remaining bytes"),
            ));
        }
        let mut params = Vec::with_capacity(p_cnt);
        for _ in 0..p_cnt {
            params.push(read_val_type(bytes, byte_position, base_off)?);
        }
        let r_cnt = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))? as usize;
        if r_cnt > bytes.len().saturating_sub(*byte_position) {
            return Err(ValidationError::new(
                base_off + *byte_position,
                format!("functype result count {r_cnt} exceeds remaining bytes"),
            ));
        }
        let mut results = Vec::with_capacity(r_cnt);
        for _ in 0..r_cnt {
            results.push(read_val_type(bytes, byte_position, base_off)?);
        }
        module.types.push(FuncType { params, results });
    }
    Ok(())
}

fn decode_import_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &mut DecodedModule,
    base_off: usize,
) -> Result<(), ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
    for _ in 0..count {
        let mod_name = decode_name(bytes, byte_position)
            .map_err(|e| with_off(base_off, e))?
            .to_string();
        let field_name = decode_name(bytes, byte_position)
            .map_err(|e| with_off(base_off, e))?
            .to_string();
        let kind = read_u8(bytes, byte_position, base_off)?;
        match kind {
            0x00 => {
                let type_idx =
                    decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
                let ft = module.types.get(type_idx as usize).ok_or_else(|| {
                    ValidationError::new(
                        base_off + *byte_position,
                        format!("import function type index {type_idx} out of bounds"),
                    )
                })?;
                module.imported_funcs.push((
                    type_idx,
                    ExpectedWasmImport {
                        module: mod_name.into(),
                        name: field_name.into(),
                        params: ft.params.clone(),
                        results: ft.results.clone(),
                    },
                ));
            }
            0x01 => {
                let table = read_table_type(bytes, byte_position, base_off)?;
                module.tables.push(table);
            }
            0x02 => {
                let limits = read_limits(bytes, byte_position, base_off, true)?;
                module.memories.push(LimitsHolder { limits });
            }
            0x03 => {
                let global = read_global_type(bytes, byte_position, base_off)?;
                module.globals.push(global);
                module.imported_global_count += 1;
            }
            _ => {
                return Err(ValidationError::new(
                    base_off + *byte_position - 1,
                    format!("invalid import kind 0x{kind:02X}"),
                ));
            }
        }
    }
    Ok(())
}

fn decode_function_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &mut DecodedModule,
    base_off: usize,
) -> Result<(), ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))? as usize;
    if count > bytes.len().saturating_sub(*byte_position) {
        return Err(ValidationError::new(
            base_off + *byte_position,
            format!("function section count {count} exceeds remaining bytes"),
        ));
    }
    module.defined_func_types.reserve(count);
    for _ in 0..count {
        let type_idx = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
        if (type_idx as usize) >= module.types.len() {
            return Err(ValidationError::new(
                base_off + *byte_position,
                format!("function type index {type_idx} out of bounds"),
            ));
        }
        module.defined_func_types.push(type_idx);
    }
    Ok(())
}

fn decode_table_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &mut DecodedModule,
    base_off: usize,
) -> Result<(), ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
    for _ in 0..count {
        let table = read_table_type(bytes, byte_position, base_off)?;
        module.tables.push(table);
    }
    Ok(())
}

fn decode_memory_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &mut DecodedModule,
    base_off: usize,
) -> Result<(), ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
    for _ in 0..count {
        let limits = read_limits(bytes, byte_position, base_off, true)?;
        module.memories.push(LimitsHolder { limits });
    }
    if module.memories.len() > 1 {
        return Err(ValidationError::new(
            base_off,
            "multiple linear memories require multi-memory feature",
        ));
    }
    Ok(())
}

fn validate_const_expr(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &DecodedModule,
    expected_type: ValType,
    global_bound: usize,
    base_off: usize,
) -> Result<(), ValidationError> {
    let mut produced: Option<ValType> = None;
    loop {
        let op = read_u8(bytes, byte_position, base_off)?;
        if op == 0x0B {
            break;
        }
        let next_type = match op {
            0x41 => {
                let _ = decode_i32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
                ValType::I32
            }
            0x42 => {
                let _ = decode_i64(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
                ValType::I64
            }
            0x43 => {
                if bytes.get(*byte_position..*byte_position + 4).is_none() {
                    return Err(ValidationError::new(
                        base_off + *byte_position,
                        "EOF in f32.const",
                    ));
                }
                *byte_position += 4;
                ValType::F32
            }
            0x44 => {
                if bytes.get(*byte_position..*byte_position + 8).is_none() {
                    return Err(ValidationError::new(
                        base_off + *byte_position,
                        "EOF in f64.const",
                    ));
                }
                *byte_position += 8;
                ValType::F64
            }
            0x23 => {
                let gidx = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
                let g = module.globals.get(gidx as usize).ok_or_else(|| {
                    ValidationError::new(
                        base_off + *byte_position,
                        "global.get index out of bounds",
                    )
                })?;
                if (gidx as usize) >= global_bound || g.mutable {
                    return Err(ValidationError::new(
                        base_off + *byte_position,
                        "const expr global.get must reference earlier immutable global",
                    ));
                }
                g.val_type
            }
            0xD0 => {
                let rt = read_u8(bytes, byte_position, base_off)?;
                let refty = RefType::from_byte(rt).ok_or_else(|| {
                    ValidationError::new(base_off + *byte_position - 1, "invalid ref.null type")
                })?;
                refty.as_val_type()
            }
            0xD2 => {
                let fidx = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
                if (fidx as usize) >= module.total_funcs() {
                    return Err(ValidationError::new(
                        base_off + *byte_position,
                        "ref.func index out of bounds",
                    ));
                }
                ValType::FuncRef
            }
            other => {
                return Err(ValidationError::new(
                    base_off + *byte_position - 1,
                    format!("non-constant opcode 0x{other:02X} in const expr"),
                ));
            }
        };
        if produced.is_some() {
            return Err(ValidationError::new(
                base_off + *byte_position,
                "constant expression pushes extra value",
            ));
        }
        produced = Some(next_type);
    }
    if produced != Some(expected_type) {
        return Err(ValidationError::new(
            base_off + *byte_position,
            format!("const expr type mismatch: expected {expected_type:?}, got {produced:?}"),
        ));
    }
    Ok(())
}

fn decode_global_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &mut DecodedModule,
    base_off: usize,
) -> Result<(), ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
    for _ in 0..count {
        let value_type = read_global_type(bytes, byte_position, base_off)?;
        validate_const_expr(
            bytes,
            byte_position,
            module,
            value_type.val_type,
            module.imported_global_count,
            base_off,
        )?;
        module.globals.push(value_type);
    }
    Ok(())
}

const SEEN_EXPORT_INLINE_LIMIT: usize = 16;

fn hash_export_name(name: &str) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for byte in name.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash ^= hash >> 30;
    hash = hash.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    hash ^= hash >> 27;
    hash = hash.wrapping_mul(0x94d0_49bb_1331_11eb);
    hash ^ (hash >> 31)
}

// Small-buffer hash set for duplicate-export checks: keeps <= 16 exports on the
// stack to avoid heap allocation on small modules, then spills to an open-addressed
// power-of-two table rehashed at 75% load.
enum SeenExportNames<'a> {
    Inline {
        entries: [(u64, &'a str); SEEN_EXPORT_INLINE_LIMIT],
        len: usize,
    },
    Table {
        slots: Vec<Option<(u64, &'a str)>>,
        len: usize,
    },
}

impl<'a> SeenExportNames<'a> {
    fn with_expected_count(expected_count: usize) -> Self {
        if expected_count <= SEEN_EXPORT_INLINE_LIMIT {
            Self::Inline {
                entries: [(0, ""); SEEN_EXPORT_INLINE_LIMIT],
                len: 0,
            }
        } else {
            let slot_count = expected_count
                .min(256)
                .saturating_mul(2)
                .next_power_of_two()
                .max(64);
            Self::Table {
                slots: vec![None; slot_count],
                len: 0,
            }
        }
    }

    fn insert_into_slots(slots: &mut [Option<(u64, &'a str)>], hash: u64, name: &'a str) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        loop {
            match slots[slot_index] {
                Some((existing_hash, existing_name)) => {
                    if existing_hash == hash && existing_name == name {
                        return false;
                    }
                    slot_index = (slot_index + 1) & mask;
                }
                None => {
                    slots[slot_index] = Some((hash, name));
                    return true;
                }
            }
        }
    }

    fn insert_unique(&mut self, name: &'a str) -> bool {
        let hash = hash_export_name(name);
        match self {
            Self::Inline { entries, len } => {
                for &(existing_hash, existing_name) in &entries[..*len] {
                    if existing_hash == hash && existing_name == name {
                        return false;
                    }
                }
                if *len < SEEN_EXPORT_INLINE_LIMIT {
                    entries[*len] = (hash, name);
                    *len += 1;
                    return true;
                }
                let mut slots = vec![None; 64];
                for &(existing_hash, existing_name) in &entries[..*len] {
                    let _ = Self::insert_into_slots(&mut slots, existing_hash, existing_name);
                }
                let _ = Self::insert_into_slots(&mut slots, hash, name);
                let next_len = *len + 1;
                *self = Self::Table {
                    slots,
                    len: next_len,
                };
                true
            }
            Self::Table { slots, len } => {
                if (*len + 1) * 4 >= slots.len() * 3 {
                    let mut grown = vec![None; slots.len() * 2];
                    for entry in slots.iter().flatten() {
                        let _ = Self::insert_into_slots(&mut grown, entry.0, entry.1);
                    }
                    *slots = grown;
                }
                if Self::insert_into_slots(slots, hash, name) {
                    *len += 1;
                    true
                } else {
                    false
                }
            }
        }
    }
}

fn decode_export_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &DecodedModule,
    base_off: usize,
) -> Result<(), ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
    let mut seen_names = SeenExportNames::with_expected_count(count as usize);
    for _ in 0..count {
        let name = decode_name(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
        if !seen_names.insert_unique(name) {
            return Err(ValidationError::new(
                base_off + *byte_position,
                format!("duplicate export name `{name}`"),
            ));
        }
        let kind_b = read_u8(bytes, byte_position, base_off)?;
        let idx = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
        let in_bounds = match kind_b {
            x if x == ExportKind::Func as u8 => (idx as usize) < module.total_funcs(),
            x if x == ExportKind::Table as u8 => (idx as usize) < module.tables.len(),
            x if x == ExportKind::Memory as u8 => (idx as usize) < module.memories.len(),
            x if x == ExportKind::Global as u8 => (idx as usize) < module.globals.len(),
            _ => {
                return Err(ValidationError::new(
                    base_off + *byte_position - 1,
                    format!("invalid export kind 0x{kind_b:02X}"),
                ));
            }
        };
        if !in_bounds {
            return Err(ValidationError::new(
                base_off + *byte_position,
                format!("export `{name}` index {idx} out of bounds"),
            ));
        }
    }
    Ok(())
}

fn decode_start_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &DecodedModule,
    base_off: usize,
) -> Result<(), ValidationError> {
    let start_index = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
    let ft = module.func_type(start_index).ok_or_else(|| {
        ValidationError::new(
            base_off + *byte_position,
            "start function index out of bounds",
        )
    })?;
    if !ft.params.is_empty() || !ft.results.is_empty() {
        return Err(ValidationError::new(
            base_off + *byte_position,
            "start function must have signature () -> ()",
        ));
    }
    Ok(())
}

fn validate_elem_func_indices(
    bytes: &[u8],
    byte_position: &mut usize,
    total_funcs: usize,
    base_off: usize,
) -> Result<(), ValidationError> {
    let n = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))? as usize;
    if n > bytes.len().saturating_sub(*byte_position) {
        return Err(ValidationError::new(
            base_off + *byte_position,
            format!("element func count {n} exceeds remaining bytes"),
        ));
    }
    for _ in 0..n {
        let fidx = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
        if (fidx as usize) >= total_funcs {
            return Err(ValidationError::new(
                base_off + *byte_position,
                format!("element func index {fidx} out of bounds"),
            ));
        }
    }
    Ok(())
}

fn decode_element_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &DecodedModule,
    base_off: usize,
) -> Result<(), ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
    let total_funcs = module.total_funcs();
    for _ in 0..count {
        let flags = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
        match flags {
            0x00 => {
                if module.tables.is_empty() {
                    return Err(ValidationError::new(
                        base_off + *byte_position,
                        "element segment references missing table 0",
                    ));
                }
                validate_const_expr(
                    bytes,
                    byte_position,
                    module,
                    ValType::I32,
                    module.globals.len(),
                    base_off,
                )?;
                validate_elem_func_indices(bytes, byte_position, total_funcs, base_off)?;
            }
            0x02 => {
                let table_index =
                    decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
                if (table_index as usize) >= module.tables.len() {
                    return Err(ValidationError::new(
                        base_off + *byte_position,
                        "element table index out of bounds",
                    ));
                }
                validate_const_expr(
                    bytes,
                    byte_position,
                    module,
                    ValType::I32,
                    module.globals.len(),
                    base_off,
                )?;
                let elemkind = read_u8(bytes, byte_position, base_off)?;
                if elemkind != 0x00 {
                    return Err(ValidationError::new(
                        base_off + *byte_position - 1,
                        "unsupported elemkind",
                    ));
                }
                validate_elem_func_indices(bytes, byte_position, total_funcs, base_off)?;
            }
            _ => {
                return Err(ValidationError::new(
                    base_off + *byte_position,
                    format!("unsupported element segment flags {flags}"),
                ));
            }
        }
    }
    Ok(())
}

fn skip_data_payload(
    bytes: &[u8],
    byte_position: &mut usize,
    base_off: usize,
    truncated_msg: &'static str,
) -> Result<(), ValidationError> {
    let len = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))? as usize;
    let end = byte_position
        .checked_add(len)
        .ok_or_else(|| ValidationError::new(base_off + *byte_position, "data length overflow"))?;
    if end > bytes.len() {
        return Err(ValidationError::new(
            base_off + *byte_position,
            truncated_msg,
        ));
    }
    *byte_position = end;
    Ok(())
}

fn decode_data_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &mut DecodedModule,
    expect_memory64: bool,
    base_off: usize,
) -> Result<(), ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
    module.data_segments_seen = count;
    let address_type = if expect_memory64 {
        ValType::I64
    } else {
        ValType::I32
    };
    for _ in 0..count {
        let mode = decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
        match mode {
            0x00 => {
                if module.memories.is_empty() {
                    return Err(ValidationError::new(
                        base_off + *byte_position,
                        "active data segment without memory 0",
                    ));
                }
                validate_const_expr(
                    bytes,
                    byte_position,
                    module,
                    address_type,
                    module.globals.len(),
                    base_off,
                )?;
                skip_data_payload(
                    bytes,
                    byte_position,
                    base_off,
                    "data segment extends past section",
                )?;
            }
            0x01 => {
                skip_data_payload(
                    bytes,
                    byte_position,
                    base_off,
                    "passive data segment extends past section",
                )?;
            }
            0x02 => {
                let memory_index =
                    decode_u32(bytes, byte_position).map_err(|e| with_off(base_off, e))?;
                let memory_address = module.addr_val_type(memory_index).ok_or_else(|| {
                    ValidationError::new(
                        base_off + *byte_position,
                        "data segment memory index out of bounds",
                    )
                })?;
                validate_const_expr(
                    bytes,
                    byte_position,
                    module,
                    memory_address,
                    module.globals.len(),
                    base_off,
                )?;
                skip_data_payload(
                    bytes,
                    byte_position,
                    base_off,
                    "data segment extends past section",
                )?;
            }
            other => {
                return Err(ValidationError::new(
                    base_off + *byte_position,
                    format!("invalid data segment mode {other}"),
                ));
            }
        }
    }
    Ok(())
}

fn validate_exact_imports(
    module: &DecodedModule,
    contract: &ValidationContract,
) -> Result<(), ValidationError> {
    if module.imported_funcs.len() != contract.expected_imports.len() {
        return Err(ValidationError::new(
            0,
            format!(
                "ambient/mismatched wasm imports: emitted {} function imports, expected {} admitted imports",
                module.imported_funcs.len(),
                contract.expected_imports.len()
            ),
        ));
    }
    for (idx, (_, actual)) in module.imported_funcs.iter().enumerate() {
        if !contract.expected_imports.contains(actual) {
            return Err(ValidationError::new(
                0,
                format!(
                    "unadmitted ambient import #{idx}: `{}::{}` {:?}",
                    actual.module, actual.name, actual.params
                ),
            ));
        }
    }
    Ok(())
}

// =============================================================================
// Structured control & operand stack type checker
// =============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StackVal {
    Known(ValType),
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ControlKind {
    Function,
    Block,
    Loop,
    If,
    Else,
}

#[derive(Debug, Clone, Copy)]
enum FrameTypes<'a> {
    Empty,
    Single(ValType),
    Slice(&'a [ValType]),
}

impl<'a> FrameTypes<'a> {
    #[inline]
    fn from_slice(slice: &'a [ValType]) -> Self {
        if slice.is_empty() {
            Self::Empty
        } else {
            Self::Slice(slice)
        }
    }

    #[inline]
    fn as_slice(&self) -> &[ValType] {
        match self {
            Self::Empty => &[],
            Self::Single(vt) => core::slice::from_ref(vt),
            Self::Slice(slice) => slice,
        }
    }
}

impl PartialEq for FrameTypes<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for FrameTypes<'_> {}

#[derive(Debug, Clone, Copy)]
struct ControlFrame<'a> {
    kind: ControlKind,
    start_types: FrameTypes<'a>, // Branch target types for `Loop`; entry stack types for `Block`/`If`/`Else`.
    end_types: FrameTypes<'a>, // Branch target types for `Block`/`If`/`Else`/`Function`, and stack shape at `End`.
    height: usize, // `val_stack.len()` upon entering this frame; restores stack on `unreachable`/`br`.
    unreachable: bool, // True after an unconditional transfer (`unreachable`, `br`, `br_table`, `return`); enables polymorphic pops.
}

impl<'a> ControlFrame<'a> {
    #[inline]
    fn label_types(self) -> FrameTypes<'a> {
        match self.kind {
            ControlKind::Loop => self.start_types,
            ControlKind::Function | ControlKind::Block | ControlKind::If | ControlKind::Else => {
                self.end_types
            }
        }
    }
}

// Reused across all function bodies in a module so validation allocates once per section.
#[derive(Default)]
struct ValidatorScratch<'a> {
    locals: Vec<ValType>,
    val_stack: Vec<StackVal>,
    ctrl_stack: Vec<ControlFrame<'a>>,
    br_table_labels: Vec<u32>,
}

struct TypeChecker<'a, 's> {
    module: &'a DecodedModule,
    scratch: &'s mut ValidatorScratch<'a>,
    addr_type: ValType,
    base_off: usize,
    last_op: u8,
}

impl<'a> TypeChecker<'a, '_> {
    fn push_val(&mut self, vt: ValType) {
        self.scratch.val_stack.push(StackVal::Known(vt));
    }

    fn push_vals(&mut self, types: &[ValType]) {
        for &vt in types {
            self.push_val(vt);
        }
    }

    fn pop_val(&mut self, off: usize) -> Result<StackVal, ValidationError> {
        let frame = self
            .scratch
            .ctrl_stack
            .last()
            .ok_or_else(|| ValidationError::new(off, "empty control stack"))?;
        if self.scratch.val_stack.len() == frame.height {
            if frame.unreachable {
                return Ok(StackVal::Unknown);
            }
            return Err(ValidationError::new(
                off,
                format!(
                    "operand stack underflow at op {:#04x} (frame={:?}, height={}, stack={:?})",
                    self.last_op, frame.kind, frame.height, self.scratch.val_stack
                ),
            ));
        }
        Ok(self.scratch.val_stack.pop().unwrap())
    }

    fn pop_expect(&mut self, expected: ValType, off: usize) -> Result<StackVal, ValidationError> {
        let actual = self.pop_val(off)?;
        match actual {
            StackVal::Unknown => Ok(StackVal::Known(expected)),
            StackVal::Known(t) if t == expected => Ok(StackVal::Known(t)),
            StackVal::Known(t) => Err(ValidationError::new(
                off,
                format!("type mismatch on operand stack: expected {expected:?}, got {t:?}"),
            )),
        }
    }

    fn pop_expect_slice(
        &mut self,
        expected: &[ValType],
        off: usize,
    ) -> Result<(), ValidationError> {
        for &vt in expected.iter().rev() {
            self.pop_expect(vt, off)?;
        }
        Ok(())
    }

    fn check_unop(
        &mut self,
        input: ValType,
        result: ValType,
        off: usize,
    ) -> Result<(), ValidationError> {
        self.pop_expect(input, off)?;
        self.push_val(result);
        Ok(())
    }

    fn check_binop(
        &mut self,
        top: ValType,
        next: ValType,
        result: ValType,
        off: usize,
    ) -> Result<(), ValidationError> {
        self.pop_expect(top, off)?;
        self.pop_expect(next, off)?;
        self.push_val(result);
        Ok(())
    }

    fn check_load(
        &mut self,
        body: &[u8],
        byte_position: &mut usize,
        max_align: u32,
        address: ValType,
        result: ValType,
        off: usize,
    ) -> Result<(), ValidationError> {
        let _ = self.read_memarg(body, byte_position, max_align)?;
        self.pop_expect(address, off)?;
        self.push_val(result);
        Ok(())
    }

    fn check_store(
        &mut self,
        body: &[u8],
        byte_position: &mut usize,
        max_align: u32,
        address: ValType,
        value: ValType,
        off: usize,
    ) -> Result<(), ValidationError> {
        let _ = self.read_memarg(body, byte_position, max_align)?;
        self.pop_expect(value, off)?;
        self.pop_expect(address, off)?;
        Ok(())
    }

    fn check_indirect_call(
        &mut self,
        body: &[u8],
        byte_position: &mut usize,
        caller_results: &[ValType],
        is_return: bool,
        off: usize,
    ) -> Result<(), ValidationError> {
        let label = if is_return {
            "return_call_indirect"
        } else {
            "call_indirect"
        };
        let type_index = decode_u32(body, byte_position).map_err(|e| with_off(self.base_off, e))?;
        let table_index =
            decode_u32(body, byte_position).map_err(|e| with_off(self.base_off, e))?;
        let table = self
            .module
            .tables
            .get(table_index as usize)
            .ok_or_else(|| {
                ValidationError::new(off, format!("{label} table index out of bounds"))
            })?;
        if table.elem_type != RefType::FuncRef {
            return Err(ValidationError::new(
                off,
                format!("{label} table must have funcref element type"),
            ));
        }
        let ft = self.module.types.get(type_index as usize).ok_or_else(|| {
            ValidationError::new(off, format!("{label} type index out of bounds"))
        })?;
        if is_return && ft.results != caller_results {
            return Err(ValidationError::new(
                off,
                "return_call_indirect callee results do not match caller results",
            ));
        }
        self.pop_expect(ValType::I32, off)?;
        self.pop_expect_slice(&ft.params, off)?;
        if is_return {
            self.unreachable(off)?;
        } else {
            self.push_vals(&ft.results);
        }
        Ok(())
    }

    fn pop_frame(&mut self, off: usize) -> Result<ControlFrame<'a>, ValidationError> {
        let frame = *self
            .scratch
            .ctrl_stack
            .last()
            .ok_or_else(|| ValidationError::new(off, "empty control stack"))?;
        self.pop_expect_slice(frame.end_types.as_slice(), off)?;
        if self.scratch.val_stack.len() != frame.height {
            return Err(ValidationError::new(
                off,
                format!(
                    "control frame stack height mismatch at end: expected {}, got {} (val_stack={:?}, kind={:?})",
                    frame.height,
                    self.scratch.val_stack.len(),
                    self.scratch.val_stack,
                    frame.kind
                ),
            ));
        }
        self.scratch.ctrl_stack.pop();
        Ok(frame)
    }

    fn push_frame(
        &mut self,
        kind: ControlKind,
        parameters: FrameTypes<'a>,
        results: FrameTypes<'a>,
    ) {
        let height = self.scratch.val_stack.len();
        self.scratch.ctrl_stack.push(ControlFrame {
            kind,
            start_types: parameters,
            end_types: results,
            height,
            unreachable: false,
        });
        self.push_vals(parameters.as_slice());
    }

    fn unreachable(&mut self, off: usize) -> Result<(), ValidationError> {
        let frame = self
            .scratch
            .ctrl_stack
            .last_mut()
            .ok_or_else(|| ValidationError::new(off, "empty control stack"))?;
        self.scratch.val_stack.truncate(frame.height);
        frame.unreachable = true;
        Ok(())
    }

    fn label_frame(&self, depth: u32, off: usize) -> Result<ControlFrame<'a>, ValidationError> {
        let idx_from_top = depth as usize;
        if idx_from_top >= self.scratch.ctrl_stack.len() {
            return Err(ValidationError::new(
                off,
                format!("branch label depth {depth} out of bounds"),
            ));
        }
        Ok(self.scratch.ctrl_stack[self.scratch.ctrl_stack.len() - 1 - idx_from_top])
    }

    fn block_sig(
        &self,
        bt: BlockType,
        off: usize,
    ) -> Result<(FrameTypes<'a>, FrameTypes<'a>), ValidationError> {
        match bt {
            BlockType::Empty => Ok((FrameTypes::Empty, FrameTypes::Empty)),
            BlockType::Val(vt) => Ok((FrameTypes::Empty, FrameTypes::Single(vt))),
            BlockType::TypeIdx(idx) => {
                let ft = self.module.types.get(idx as usize).ok_or_else(|| {
                    ValidationError::new(off, format!("block type index {idx} out of bounds"))
                })?;
                Ok((
                    FrameTypes::from_slice(&ft.params),
                    FrameTypes::from_slice(&ft.results),
                ))
            }
        }
    }

    fn read_block_type(
        &self,
        bytes: &[u8],
        byte_position: &mut usize,
    ) -> Result<BlockType, ValidationError> {
        let b = *bytes.get(*byte_position).ok_or_else(|| {
            ValidationError::new(self.base_off + *byte_position, "EOF in blocktype")
        })?;
        if b == 0x40 {
            *byte_position += 1;
            return Ok(BlockType::Empty);
        }
        if let Some(vt) = ValType::from_byte(b) {
            *byte_position += 1;
            return Ok(BlockType::Val(vt));
        }
        let s33 = decode_i33(bytes, byte_position).map_err(|e| with_off(self.base_off, e))?;
        let idx = u32::try_from(s33).map_err(|_| {
            ValidationError::new(self.base_off + *byte_position, "negative block type index")
        })?;
        Ok(BlockType::TypeIdx(idx))
    }

    fn read_memarg(
        &self,
        bytes: &[u8],
        byte_position: &mut usize,
        natural_max_align_pow2: u32,
    ) -> Result<MemArg, ValidationError> {
        if self.module.memories.is_empty() {
            return Err(ValidationError::new(
                self.base_off + *byte_position,
                "memory instruction without linear memory 0",
            ));
        }
        let align = decode_u32(bytes, byte_position).map_err(|e| with_off(self.base_off, e))?;
        if align > natural_max_align_pow2 {
            return Err(ValidationError::new(
                self.base_off + *byte_position,
                format!("alignment {align} exceeds natural alignment {natural_max_align_pow2}"),
            ));
        }
        let offset = decode_u64(bytes, byte_position).map_err(|e| with_off(self.base_off, e))?;
        if self.addr_type == ValType::I32 && offset > u64::from(u32::MAX) {
            return Err(ValidationError::new(
                self.base_off + *byte_position,
                "wasm32 memarg offset exceeds u32::MAX",
            ));
        }
        Ok(MemArg { align, offset })
    }

    fn read_atomic_memarg(
        &self,
        bytes: &[u8],
        byte_position: &mut usize,
        exact_align_pow2: u32,
    ) -> Result<MemArg, ValidationError> {
        let memarg = self.read_memarg(bytes, byte_position, exact_align_pow2)?;
        if memarg.align != exact_align_pow2 {
            return Err(ValidationError::new(
                self.base_off + *byte_position,
                format!(
                    "atomic instruction alignment {} must equal natural alignment {exact_align_pow2}",
                    memarg.align
                ),
            ));
        }
        Ok(memarg)
    }
}

fn decode_and_validate_code_section(
    bytes: &[u8],
    byte_position: &mut usize,
    module: &DecodedModule,
    expect_memory64: bool,
    sec_off: usize,
) -> Result<usize, ValidationError> {
    let count = decode_u32(bytes, byte_position).map_err(|e| with_off(sec_off, e))? as usize;
    if count != module.defined_func_types.len() {
        return Err(ValidationError::new(
            sec_off,
            format!(
                "code section count ({count}) != function section count ({})",
                module.defined_func_types.len()
            ),
        ));
    }

    let address_type = if expect_memory64 {
        ValType::I64
    } else {
        ValType::I32
    };
    let mut scratch = ValidatorScratch::default();

    for func_idx in 0..count {
        let type_idx = module.defined_func_types[func_idx];
        let ft = &module.types[type_idx as usize];
        let body_len = decode_u32(bytes, byte_position).map_err(|e| with_off(sec_off, e))? as usize;
        let body_start = *byte_position;
        let body_end = body_start
            .checked_add(body_len)
            .ok_or_else(|| ValidationError::new(sec_off + body_start, "code body overflow"))?;
        let body = bytes
            .get(body_start..body_end)
            .ok_or_else(|| ValidationError::new(sec_off + body_start, "code body past section"))?;
        *byte_position = body_end;

        validate_function_body(
            body,
            ft,
            module,
            address_type,
            sec_off + body_start,
            &mut scratch,
        )
        .map_err(|e| {
            ValidationError::new(
                e.offset,
                format!("func[{func_idx}] ({:?}): {}", ft, e.message),
            )
        })?;
    }

    Ok(count)
}

// Note: wrap helper so DecodedModule can record code_bodies_seen cleanly.
fn validate_function_body<'a>(
    body: &[u8],
    signature: &'a FuncType,
    module: &'a DecodedModule,
    addr_type: ValType,
    base_off: usize,
    scratch: &mut ValidatorScratch<'a>,
) -> Result<(), ValidationError> {
    let mut pos = 0usize;
    scratch.locals.clear();
    scratch.locals.extend_from_slice(&signature.params);
    let local_groups = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
    for _ in 0..local_groups {
        let n = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
        let vt = read_val_type(body, &mut pos, base_off)?;
        if scratch.locals.len().saturating_add(n as usize) > 1_000_000 {
            return Err(ValidationError::new(
                base_off + pos,
                "excessive local count",
            ));
        }
        scratch.locals.resize(scratch.locals.len() + n as usize, vt);
    }

    scratch.val_stack.clear();
    scratch.ctrl_stack.clear();
    scratch.ctrl_stack.push(ControlFrame {
        kind: ControlKind::Function,
        start_types: FrameTypes::Empty,
        end_types: FrameTypes::from_slice(&signature.results),
        height: 0,
        unreachable: false,
    });

    let mut tc = TypeChecker {
        module,
        scratch,
        addr_type,
        base_off,
        last_op: 0,
    };

    while pos < body.len() {
        let op_off = base_off + pos;
        let op = read_u8(body, &mut pos, base_off)?;
        tc.last_op = op;
        match op {
            0x00 => tc.unreachable(op_off)?,
            0x01 => {} // nop
            0x02 => {
                let bt = tc.read_block_type(body, &mut pos)?;
                let (p, r) = tc.block_sig(bt, op_off)?;
                tc.pop_expect_slice(p.as_slice(), op_off)?;
                tc.push_frame(ControlKind::Block, p, r);
            }
            0x03 => {
                let bt = tc.read_block_type(body, &mut pos)?;
                let (p, r) = tc.block_sig(bt, op_off)?;
                tc.pop_expect_slice(p.as_slice(), op_off)?;
                tc.push_frame(ControlKind::Loop, p, r);
            }
            0x04 => {
                let bt = tc.read_block_type(body, &mut pos)?;
                let (p, r) = tc.block_sig(bt, op_off)?;
                tc.pop_expect(ValType::I32, op_off)?;
                tc.pop_expect_slice(p.as_slice(), op_off)?;
                tc.push_frame(ControlKind::If, p, r);
            }
            0x05 => {
                let frame = tc.pop_frame(op_off)?;
                if frame.kind != ControlKind::If {
                    return Err(ValidationError::new(
                        op_off,
                        "unexpected `else` outside `if`",
                    ));
                }
                tc.push_frame(ControlKind::Else, frame.start_types, frame.end_types);
            }
            0x0B => {
                let frame = tc.pop_frame(op_off)?;
                if frame.kind == ControlKind::If && frame.start_types != frame.end_types {
                    return Err(ValidationError::new(
                        op_off,
                        "`if` without `else` must preserve stack types",
                    ));
                }
                tc.push_vals(frame.end_types.as_slice());
                if tc.scratch.ctrl_stack.is_empty() {
                    break;
                }
            }
            0x0C => {
                let depth = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let lbl = tc.label_frame(depth, op_off)?.label_types();
                tc.pop_expect_slice(lbl.as_slice(), op_off)?;
                tc.unreachable(op_off)?;
            }
            0x0D => {
                let depth = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                tc.pop_expect(ValType::I32, op_off)?;
                let lbl = tc.label_frame(depth, op_off)?.label_types();
                tc.pop_expect_slice(lbl.as_slice(), op_off)?;
                tc.push_vals(lbl.as_slice());
            }
            0x0E => {
                let n = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                if (n as usize) > body.len().saturating_sub(pos) {
                    return Err(ValidationError::new(
                        op_off,
                        "br_table label count exceeds remaining bytes",
                    ));
                }
                tc.scratch.br_table_labels.clear();
                tc.scratch.br_table_labels.reserve(n as usize);
                for _ in 0..n {
                    tc.scratch
                        .br_table_labels
                        .push(decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?);
                }
                let default = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                tc.pop_expect(ValType::I32, op_off)?;
                let default_lbl = tc.label_frame(default, op_off)?.label_types();
                let arity = default_lbl.as_slice().len();
                for label_index in 0..tc.scratch.br_table_labels.len() {
                    let lbl = tc.scratch.br_table_labels[label_index];
                    let target = tc.label_frame(lbl, op_off)?.label_types();
                    if target.as_slice().len() != arity {
                        return Err(ValidationError::new(
                            op_off,
                            "br_table label arity mismatch",
                        ));
                    }
                    tc.pop_expect_slice(target.as_slice(), op_off)?;
                    tc.push_vals(target.as_slice());
                }
                tc.pop_expect_slice(default_lbl.as_slice(), op_off)?;
                tc.unreachable(op_off)?;
            }
            0x0F => {
                tc.pop_expect_slice(&signature.results, op_off)?;
                tc.unreachable(op_off)?;
            }
            0x10 => {
                let fidx = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let ft = module.func_type(fidx).ok_or_else(|| {
                    ValidationError::new(op_off, format!("call func index {fidx} out of bounds"))
                })?;
                tc.pop_expect_slice(&ft.params, op_off).map_err(|e| {
                    ValidationError::new(
                        e.offset,
                        format!("{} calling func[{fidx}] ({ft:?})", e.message),
                    )
                })?;
                tc.push_vals(&ft.results);
            }
            0x11 => tc.check_indirect_call(body, &mut pos, &signature.results, false, op_off)?,
            0x12 => {
                let fidx = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let ft = module.func_type(fidx).ok_or_else(|| {
                    ValidationError::new(op_off, "return_call func index out of bounds")
                })?;
                if ft.results != signature.results {
                    return Err(ValidationError::new(
                        op_off,
                        "return_call callee results do not match caller results",
                    ));
                }
                tc.pop_expect_slice(&ft.params, op_off)?;
                tc.unreachable(op_off)?;
            }
            0x13 => tc.check_indirect_call(body, &mut pos, &signature.results, true, op_off)?,
            0x1A => {
                let _ = tc.pop_val(op_off)?;
            }
            0x1B => {
                tc.pop_expect(ValType::I32, op_off)?;
                let b = tc.pop_val(op_off)?;
                let a = tc.pop_val(op_off)?;
                match (a, b) {
                    (StackVal::Known(ta), StackVal::Known(tb)) if ta == tb => tc.push_val(ta),
                    (StackVal::Known(t), StackVal::Unknown)
                    | (StackVal::Unknown, StackVal::Known(t)) => tc.push_val(t),
                    (StackVal::Unknown, StackVal::Unknown) => {
                        tc.scratch.val_stack.push(StackVal::Unknown)
                    }
                    (StackVal::Known(ta), StackVal::Known(tb)) => {
                        return Err(ValidationError::new(
                            op_off,
                            format!("select type mismatch: {ta:?} vs {tb:?}"),
                        ));
                    }
                }
            }
            0x1C => {
                let cnt = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                if cnt != 1 {
                    return Err(ValidationError::new(
                        op_off,
                        "typed select must have arity 1",
                    ));
                }
                let vt = read_val_type(body, &mut pos, base_off)?;
                tc.pop_expect(ValType::I32, op_off)?;
                tc.pop_expect(vt, op_off)?;
                tc.pop_expect(vt, op_off)?;
                tc.push_val(vt);
            }
            0x20 => {
                let lidx = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let vt = *tc.scratch.locals.get(lidx as usize).ok_or_else(|| {
                    ValidationError::new(op_off, format!("local.get {lidx} out of bounds"))
                })?;
                tc.push_val(vt);
            }
            0x21 => {
                let lidx = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let vt = *tc.scratch.locals.get(lidx as usize).ok_or_else(|| {
                    ValidationError::new(op_off, format!("local.set {lidx} out of bounds"))
                })?;
                tc.pop_expect(vt, op_off)?;
            }
            0x22 => {
                let lidx = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let vt = *tc.scratch.locals.get(lidx as usize).ok_or_else(|| {
                    ValidationError::new(op_off, format!("local.tee {lidx} out of bounds"))
                })?;
                tc.pop_expect(vt, op_off)?;
                tc.push_val(vt);
            }
            0x23 => {
                let gidx = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let g = module.globals.get(gidx as usize).ok_or_else(|| {
                    ValidationError::new(op_off, format!("global.get {gidx} out of bounds"))
                })?;
                tc.push_val(g.val_type);
            }
            0x24 => {
                let gidx = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let g = module.globals.get(gidx as usize).ok_or_else(|| {
                    ValidationError::new(op_off, format!("global.set {gidx} out of bounds"))
                })?;
                if !g.mutable {
                    return Err(ValidationError::new(
                        op_off,
                        format!("global.set on immutable global {gidx}"),
                    ));
                }
                tc.pop_expect(g.val_type, op_off)?;
            }
            // Loads
            0x28 => tc.check_load(body, &mut pos, 2, addr_type, ValType::I32, op_off)?,
            0x29 => tc.check_load(body, &mut pos, 3, addr_type, ValType::I64, op_off)?,
            0x2A => tc.check_load(body, &mut pos, 2, addr_type, ValType::F32, op_off)?,
            0x2B => tc.check_load(body, &mut pos, 3, addr_type, ValType::F64, op_off)?,
            0x2C | 0x2D => tc.check_load(body, &mut pos, 0, addr_type, ValType::I32, op_off)?,
            0x2E | 0x2F => tc.check_load(body, &mut pos, 1, addr_type, ValType::I32, op_off)?,
            0x30 | 0x31 => tc.check_load(body, &mut pos, 0, addr_type, ValType::I64, op_off)?,
            0x32 | 0x33 => tc.check_load(body, &mut pos, 1, addr_type, ValType::I64, op_off)?,
            0x34 | 0x35 => tc.check_load(body, &mut pos, 2, addr_type, ValType::I64, op_off)?,
            // Stores
            0x36 => tc.check_store(body, &mut pos, 2, addr_type, ValType::I32, op_off)?,
            0x37 => tc.check_store(body, &mut pos, 3, addr_type, ValType::I64, op_off)?,
            0x38 => tc.check_store(body, &mut pos, 2, addr_type, ValType::F32, op_off)?,
            0x39 => tc.check_store(body, &mut pos, 3, addr_type, ValType::F64, op_off)?,
            0x3A => tc.check_store(body, &mut pos, 0, addr_type, ValType::I32, op_off)?,
            0x3B => tc.check_store(body, &mut pos, 1, addr_type, ValType::I32, op_off)?,
            0x3C => tc.check_store(body, &mut pos, 0, addr_type, ValType::I64, op_off)?,
            0x3D => tc.check_store(body, &mut pos, 1, addr_type, ValType::I64, op_off)?,
            0x3E => tc.check_store(body, &mut pos, 2, addr_type, ValType::I64, op_off)?,
            0x3F => {
                let memory_index = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let memory_address = module.addr_val_type(memory_index).ok_or_else(|| {
                    ValidationError::new(op_off, "memory.size index out of bounds")
                })?;
                tc.push_val(memory_address);
            }
            0x40 => {
                let memory_index = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                let memory_address = module.addr_val_type(memory_index).ok_or_else(|| {
                    ValidationError::new(op_off, "memory.grow index out of bounds")
                })?;
                tc.pop_expect(memory_address, op_off)?;
                tc.push_val(memory_address);
            }
            0x41 => {
                let _ = decode_i32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                tc.push_val(ValType::I32);
            }
            0x42 => {
                let _ = decode_i64(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                tc.push_val(ValType::I64);
            }
            0x43 => {
                if body.get(pos..pos + 4).is_none() {
                    return Err(ValidationError::new(op_off, "EOF in f32.const"));
                }
                pos += 4;
                tc.push_val(ValType::F32);
            }
            0x44 => {
                if body.get(pos..pos + 8).is_none() {
                    return Err(ValidationError::new(op_off, "EOF in f64.const"));
                }
                pos += 8;
                tc.push_val(ValType::F64);
            }
            0x45 | 0x67..=0x69 | 0xC0 | 0xC1 => {
                tc.check_unop(ValType::I32, ValType::I32, op_off)?
            }
            0x46..=0x4F | 0x6A..=0x78 => {
                tc.check_binop(ValType::I32, ValType::I32, ValType::I32, op_off)?
            }
            0x50 | 0xA7 => tc.check_unop(ValType::I64, ValType::I32, op_off)?,
            0x51..=0x5A => tc.check_binop(ValType::I64, ValType::I64, ValType::I32, op_off)?,
            0x5B..=0x60 => tc.check_binop(ValType::F32, ValType::F32, ValType::I32, op_off)?,
            0x61..=0x66 => tc.check_binop(ValType::F64, ValType::F64, ValType::I32, op_off)?,
            0x79..=0x7B | 0xC2..=0xC4 => tc.check_unop(ValType::I64, ValType::I64, op_off)?,
            0x7C..=0x8A => tc.check_binop(ValType::I64, ValType::I64, ValType::I64, op_off)?,
            0x8B..=0x91 => tc.check_unop(ValType::F32, ValType::F32, op_off)?,
            0x92..=0x98 => tc.check_binop(ValType::F32, ValType::F32, ValType::F32, op_off)?,
            0x99..=0x9F => tc.check_unop(ValType::F64, ValType::F64, op_off)?,
            0xA0..=0xA6 => tc.check_binop(ValType::F64, ValType::F64, ValType::F64, op_off)?,
            0xA8 | 0xA9 | 0xBC => tc.check_unop(ValType::F32, ValType::I32, op_off)?,
            0xAA | 0xAB => tc.check_unop(ValType::F64, ValType::I32, op_off)?,
            0xAC | 0xAD => tc.check_unop(ValType::I32, ValType::I64, op_off)?,
            0xAE | 0xAF => tc.check_unop(ValType::F32, ValType::I64, op_off)?,
            0xB0 | 0xB1 | 0xBD => tc.check_unop(ValType::F64, ValType::I64, op_off)?,
            0xB2 | 0xB3 | 0xBE => tc.check_unop(ValType::I32, ValType::F32, op_off)?,
            0xB4 | 0xB5 => tc.check_unop(ValType::I64, ValType::F32, op_off)?,
            0xB6 => tc.check_unop(ValType::F64, ValType::F32, op_off)?,
            0xB7 | 0xB8 => tc.check_unop(ValType::I32, ValType::F64, op_off)?,
            0xB9 | 0xBA | 0xBF => tc.check_unop(ValType::I64, ValType::F64, op_off)?,
            0xBB => tc.check_unop(ValType::F32, ValType::F64, op_off)?,
            0xFC => {
                let sub = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                match sub {
                    0 | 1 => tc.check_unop(ValType::F32, ValType::I32, op_off)?,
                    2 | 3 => tc.check_unop(ValType::F64, ValType::I32, op_off)?,
                    4 | 5 => tc.check_unop(ValType::F32, ValType::I64, op_off)?,
                    6 | 7 => tc.check_unop(ValType::F64, ValType::I64, op_off)?,
                    8 => {
                        let data_index =
                            decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                        let memory_index =
                            decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                        let expected_dc = module.data_count.ok_or_else(|| {
                            ValidationError::new(op_off, "memory.init requires DataCount section")
                        })?;
                        if data_index >= expected_dc {
                            return Err(ValidationError::new(
                                op_off,
                                "memory.init data index out of bounds",
                            ));
                        }
                        let memory_address =
                            module.addr_val_type(memory_index).ok_or_else(|| {
                                ValidationError::new(
                                    op_off,
                                    "memory.init memory index out of bounds",
                                )
                            })?;
                        tc.pop_expect(ValType::I32, op_off)?;
                        tc.pop_expect(ValType::I32, op_off)?;
                        tc.pop_expect(memory_address, op_off)?;
                    }
                    9 => {
                        let data_index =
                            decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                        let expected_dc = module.data_count.ok_or_else(|| {
                            ValidationError::new(op_off, "data.drop requires DataCount section")
                        })?;
                        if data_index >= expected_dc {
                            return Err(ValidationError::new(
                                op_off,
                                "data.drop data index out of bounds",
                            ));
                        }
                    }
                    10 => {
                        let destination_memory =
                            decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                        let source_memory =
                            decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                        let destination_address =
                            module.addr_val_type(destination_memory).ok_or_else(|| {
                                ValidationError::new(op_off, "memory.copy dst memory out of bounds")
                            })?;
                        let source_address =
                            module.addr_val_type(source_memory).ok_or_else(|| {
                                ValidationError::new(op_off, "memory.copy src memory out of bounds")
                            })?;
                        let length_address = if destination_address == ValType::I64
                            && source_address == ValType::I64
                        {
                            ValType::I64
                        } else {
                            ValType::I32
                        };
                        tc.pop_expect(length_address, op_off)?;
                        tc.pop_expect(source_address, op_off)?;
                        tc.pop_expect(destination_address, op_off)?;
                    }
                    11 => {
                        let memory_index =
                            decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                        let memory_address =
                            module.addr_val_type(memory_index).ok_or_else(|| {
                                ValidationError::new(op_off, "memory.fill memory out of bounds")
                            })?;
                        tc.pop_expect(memory_address, op_off)?;
                        tc.pop_expect(ValType::I32, op_off)?;
                        tc.pop_expect(memory_address, op_off)?;
                    }
                    other => {
                        return Err(ValidationError::new(
                            op_off,
                            format!("unsupported 0xFC subopcode {other}"),
                        ));
                    }
                }
            }
            0xFD => {
                let sub = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                match sub {
                    // v128.load / v128.load8x8_{s,u} / 16x4_{s,u} / 32x2_{s,u} / 8..64_splat / 32_zero / 64_zero
                    0x00 => {
                        tc.check_load(body, &mut pos, 4, tc.addr_type, ValType::V128, op_off)?
                    }
                    0x01..=0x06 | 0x0A | 0x5D => {
                        tc.check_load(body, &mut pos, 3, tc.addr_type, ValType::V128, op_off)?
                    }
                    0x07 => {
                        tc.check_load(body, &mut pos, 0, tc.addr_type, ValType::V128, op_off)?
                    }
                    0x08 => {
                        tc.check_load(body, &mut pos, 1, tc.addr_type, ValType::V128, op_off)?
                    }
                    0x09 | 0x5C => {
                        tc.check_load(body, &mut pos, 2, tc.addr_type, ValType::V128, op_off)?
                    }
                    // v128.store
                    0x0B => {
                        tc.check_store(body, &mut pos, 4, tc.addr_type, ValType::V128, op_off)?
                    }
                    // v128.{load,store}{8,16,32,64}_lane
                    0x54..=0x5B => {
                        let is_store = sub >= 0x58;
                        let shift = sub - if is_store { 0x58 } else { 0x54 };
                        let (max_align, max_lane) = (shift, 16u8 >> shift);
                        let _ = tc.read_memarg(body, &mut pos, max_align)?;
                        let lane = read_u8(body, &mut pos, base_off)?;
                        if lane >= max_lane {
                            return Err(ValidationError::new(
                                op_off,
                                format!("SIMD lane index {lane} out of bounds (< {max_lane})"),
                            ));
                        }
                        tc.pop_expect(ValType::V128, op_off)?;
                        tc.pop_expect(tc.addr_type, op_off)?;
                        if !is_store {
                            tc.push_val(ValType::V128);
                        }
                    }
                    // v128.const
                    0x0C => {
                        let end = pos
                            .checked_add(16)
                            .filter(|&e| e <= body.len())
                            .ok_or_else(|| ValidationError::new(op_off, "EOF in v128.const"))?;
                        pos = end;
                        tc.push_val(ValType::V128);
                    }
                    // i8x16.shuffle
                    0x0D => {
                        let end = pos
                            .checked_add(16)
                            .filter(|&e| e <= body.len())
                            .ok_or_else(|| ValidationError::new(op_off, "EOF in i8x16.shuffle"))?;
                        for &lane in &body[pos..end] {
                            if lane >= 32 {
                                return Err(ValidationError::new(
                                    op_off,
                                    format!("i8x16.shuffle lane {lane} >= 32"),
                                ));
                            }
                        }
                        pos = end;
                        tc.pop_expect(ValType::V128, op_off)?;
                        tc.pop_expect(ValType::V128, op_off)?;
                        tc.push_val(ValType::V128);
                    }
                    // i8x16.swizzle
                    0x0E => tc.check_binop(ValType::V128, ValType::V128, ValType::V128, op_off)?,
                    // splats
                    0x0F..=0x11 => tc.check_unop(ValType::I32, ValType::V128, op_off)?,
                    0x12 => tc.check_unop(ValType::I64, ValType::V128, op_off)?,
                    0x13 => tc.check_unop(ValType::F32, ValType::V128, op_off)?,
                    0x14 => tc.check_unop(ValType::F64, ValType::V128, op_off)?,
                    // extract_lane / replace_lane
                    0x15..=0x22 => {
                        let (is_replace, lane_limit, scalar) = match sub {
                            0x15 | 0x16 => (false, 16u8, ValType::I32),
                            0x17 => (true, 16, ValType::I32),
                            0x18 | 0x19 => (false, 8, ValType::I32),
                            0x1A => (true, 8, ValType::I32),
                            0x1B => (false, 4, ValType::I32),
                            0x1C => (true, 4, ValType::I32),
                            0x1D => (false, 2, ValType::I64),
                            0x1E => (true, 2, ValType::I64),
                            0x1F => (false, 4, ValType::F32),
                            0x20 => (true, 4, ValType::F32),
                            0x21 => (false, 2, ValType::F64),
                            _ => (true, 2, ValType::F64),
                        };
                        let lane = read_u8(body, &mut pos, base_off)?;
                        if lane >= lane_limit {
                            return Err(ValidationError::new(
                                op_off,
                                format!("SIMD lane index {lane} out of bounds (< {lane_limit})"),
                            ));
                        }
                        if is_replace {
                            tc.pop_expect(scalar, op_off)?;
                            tc.pop_expect(ValType::V128, op_off)?;
                            tc.push_val(ValType::V128);
                        } else {
                            tc.pop_expect(ValType::V128, op_off)?;
                            tc.push_val(scalar);
                        }
                    }
                    // v128.bitselect
                    0x52 => {
                        tc.pop_expect(ValType::V128, op_off)?;
                        tc.pop_expect(ValType::V128, op_off)?;
                        tc.pop_expect(ValType::V128, op_off)?;
                        tc.push_val(ValType::V128);
                    }
                    // v128.any_true, all_true, bitmask -> (v128) -> i32
                    0x53 | 0x63 | 0x64 | 0x83 | 0x84 | 0xA3 | 0xA4 | 0xC3 | 0xC4 => {
                        tc.check_unop(ValType::V128, ValType::I32, op_off)?;
                    }
                    // SIMD shifts: (v128, i32) -> v128
                    0x6B..=0x6D | 0x8B..=0x8D | 0xAB..=0xAD | 0xCB..=0xCD => {
                        tc.check_binop(ValType::I32, ValType::V128, ValType::V128, op_off)?;
                    }
                    // Unary v128 -> v128
                    0x4D
                    | 0x5E
                    | 0x5F
                    | 0x60..=0x62
                    | 0x67..=0x6A
                    | 0x74..=0x75
                    | 0x7A
                    | 0x7C..=0x7F
                    | 0x80..=0x81
                    | 0x87..=0x8A
                    | 0x94
                    | 0xA0..=0xA1
                    | 0xA7..=0xAA
                    | 0xC0..=0xC1
                    | 0xC7..=0xCA
                    | 0xE0..=0xE1
                    | 0xE3
                    | 0xEC..=0xED
                    | 0xEF
                    | 0xF8..=0xFF => {
                        tc.pop_expect(ValType::V128, op_off)?;
                        tc.push_val(ValType::V128);
                    }
                    // Binary (v128, v128) -> v128
                    0x23..=0x4C
                    | 0x4E..=0x51
                    | 0x65..=0x66
                    | 0x6E..=0x73
                    | 0x76..=0x79
                    | 0x7B
                    | 0x82
                    | 0x85..=0x86
                    | 0x8E..=0x93
                    | 0x95..=0x99
                    | 0x9B..=0x9F
                    | 0xAE
                    | 0xB1
                    | 0xB5..=0xBA
                    | 0xBC..=0xBF
                    | 0xCE
                    | 0xD1
                    | 0xD5..=0xDF
                    | 0xE4..=0xEB
                    | 0xF0..=0xF7 => {
                        tc.pop_expect(ValType::V128, op_off)?;
                        tc.pop_expect(ValType::V128, op_off)?;
                        tc.push_val(ValType::V128);
                    }
                    other => {
                        return Err(ValidationError::new(
                            op_off,
                            format!("unsupported 0xFD SIMD subopcode 0x{other:02X}"),
                        ));
                    }
                }
            }
            0xFE => {
                let sub = decode_u32(body, &mut pos).map_err(|e| with_off(base_off, e))?;
                match sub {
                    // memory.atomic.notify
                    0x00 => {
                        let _ = tc.read_atomic_memarg(body, &mut pos, 2)?;
                        tc.pop_expect(ValType::I32, op_off)?;
                        tc.pop_expect(tc.addr_type, op_off)?;
                        tc.push_val(ValType::I32);
                    }
                    // memory.atomic.wait32
                    0x01 => {
                        let _ = tc.read_atomic_memarg(body, &mut pos, 2)?;
                        tc.pop_expect(ValType::I64, op_off)?;
                        tc.pop_expect(ValType::I32, op_off)?;
                        tc.pop_expect(tc.addr_type, op_off)?;
                        tc.push_val(ValType::I32);
                    }
                    // memory.atomic.wait64
                    0x02 => {
                        let _ = tc.read_atomic_memarg(body, &mut pos, 3)?;
                        tc.pop_expect(ValType::I64, op_off)?;
                        tc.pop_expect(ValType::I64, op_off)?;
                        tc.pop_expect(tc.addr_type, op_off)?;
                        tc.push_val(ValType::I32);
                    }
                    // atomic.fence 0x00
                    0x03 => {
                        let reserved = read_u8(body, &mut pos, base_off)?;
                        if reserved != 0x00 {
                            return Err(ValidationError::new(
                                op_off,
                                format!(
                                    "atomic.fence expects reserved byte 0x00, got 0x{reserved:02X}"
                                ),
                            ));
                        }
                    }
                    // Atomic loads
                    0x10..=0x16 => {
                        let (max_align, value_type) = atomic_mem_info(sub - 0x10);
                        let _ = tc.read_atomic_memarg(body, &mut pos, max_align)?;
                        tc.pop_expect(tc.addr_type, op_off)?;
                        tc.push_val(value_type);
                    }
                    // Atomic stores
                    0x17..=0x1D => {
                        let (max_align, value_type) = atomic_mem_info(sub - 0x17);
                        let _ = tc.read_atomic_memarg(body, &mut pos, max_align)?;
                        tc.pop_expect(value_type, op_off)?;
                        tc.pop_expect(tc.addr_type, op_off)?;
                    }
                    // Atomic RMW (add, sub, and, or, xor, xchg)
                    0x1E..=0x47 => {
                        let (max_align, value_type) = atomic_mem_info((sub - 0x1E) % 7);
                        let _ = tc.read_atomic_memarg(body, &mut pos, max_align)?;
                        tc.pop_expect(value_type, op_off)?;
                        tc.pop_expect(tc.addr_type, op_off)?;
                        tc.push_val(value_type);
                    }
                    // Atomic cmpxchg
                    0x48..=0x4E => {
                        let (max_align, value_type) = atomic_mem_info(sub - 0x48);
                        let _ = tc.read_atomic_memarg(body, &mut pos, max_align)?;
                        tc.pop_expect(value_type, op_off)?;
                        tc.pop_expect(value_type, op_off)?;
                        tc.pop_expect(tc.addr_type, op_off)?;
                        tc.push_val(value_type);
                    }
                    other => {
                        return Err(ValidationError::new(
                            op_off,
                            format!("unsupported 0xFE atomic subopcode 0x{other:02X}"),
                        ));
                    }
                }
            }
            other => {
                return Err(ValidationError::new(
                    op_off,
                    format!("unsupported or invalid opcode 0x{other:02X}"),
                ));
            }
        }
    }

    if !tc.scratch.ctrl_stack.is_empty() {
        return Err(ValidationError::new(
            base_off + pos,
            "unclosed control block at end of function body",
        ));
    }
    if pos != body.len() {
        return Err(ValidationError::new(
            base_off + pos,
            format!("trailing {} bytes after function `end`", body.len() - pos),
        ));
    }
    Ok(())
}

#[inline]
const fn atomic_mem_info(kind: u32) -> (u32, ValType) {
    match kind {
        0 => (2, ValType::I32),
        1 => (3, ValType::I64),
        2 => (0, ValType::I32),
        3 => (1, ValType::I32),
        4 => (0, ValType::I64),
        5 => (1, ValType::I64),
        _ => (2, ValType::I64),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::codec::{DefinedFunction, Instruction, WasmModule};

    #[test]
    fn validator_accepts_multi_function_control_flow_and_polymorphic_stack() {
        let mut module = WasmModule::default();
        let sig_i32_to_i32 = module.intern_type(FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I32],
        });
        // Multi-value block type: (i32) -> (i32).
        let block_signature = sig_i32_to_i32;

        // Function 0: block(TypeIdx), loop(TypeIdx), if/else, br_if, br_table.
        module.functions.push(DefinedFunction {
            type_idx: sig_i32_to_i32,
            name: None,
            locals: vec![ValType::I32],
            body: vec![
                Instruction::LocalGet(0),
                Instruction::Block(BlockType::TypeIdx(block_signature)),
                Instruction::Loop(BlockType::TypeIdx(block_signature)),
                Instruction::LocalSet(1),
                Instruction::LocalGet(1),
                Instruction::If(BlockType::Val(ValType::I32)),
                Instruction::I32Const(7),
                Instruction::I32Const(1),
                Instruction::BrIf(2),
                Instruction::Else,
                Instruction::I32Const(9),
                Instruction::I32Const(2),
                Instruction::BrTable {
                    labels: vec![0, 1, 2],
                    default: 3,
                },
                Instruction::End,
                Instruction::End,
                Instruction::End,
            ],
        });
        // Function 1: reuses scratch after Function 0, exercises early `return` + polymorphic `unreachable`.
        module.functions.push(DefinedFunction {
            type_idx: sig_i32_to_i32,
            name: None,
            locals: Vec::new(),
            body: vec![
                Instruction::LocalGet(0),
                Instruction::Return,
                Instruction::Unreachable,
                Instruction::I32Add,
            ],
        });

        let bytes = module.encode();
        let contract = ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        };
        validate_wasm_binary(&bytes, &contract).expect("valid multi-function module must pass");
    }

    #[test]
    fn validator_rejects_if_without_else_mismatch_and_br_table_arity_mismatch() {
        let contract = ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        };

        // Case 1: `if (result i32)` without `else` must be rejected.
        let mut bad_if = WasmModule::default();
        let signature = bad_if.intern_type(FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I32],
        });
        bad_if.functions.push(DefinedFunction {
            type_idx: signature,
            name: None,
            locals: Vec::new(),
            body: vec![
                Instruction::LocalGet(0),
                Instruction::If(BlockType::Val(ValType::I32)),
                Instruction::I32Const(1),
                Instruction::End,
            ],
        });
        let error = validate_wasm_binary(&bad_if.encode(), &contract)
            .expect_err("if without else producing i32 must fail");
        assert!(error.message.contains("`if` without `else`"));

        // Case 2: `br_table` targeting blocks of mismatched result arity must fail.
        let mut bad_br_table = WasmModule::default();
        let sig2 = bad_br_table.intern_type(FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I32],
        });
        bad_br_table.functions.push(DefinedFunction {
            type_idx: sig2,
            name: None,
            locals: Vec::new(),
            body: vec![
                Instruction::Block(BlockType::Empty),
                Instruction::LocalGet(0),
                Instruction::BrTable {
                    labels: vec![0],
                    default: 1,
                },
                Instruction::End,
                Instruction::I32Const(0),
            ],
        });
        let err2 = validate_wasm_binary(&bad_br_table.encode(), &contract)
            .expect_err("br_table with mismatched label arity must fail");
        assert!(err2.message.contains("br_table label arity mismatch"));
    }

    #[test]
    fn validator_accepts_many_unique_exports_and_rejects_duplicate_past_inline_limit() {
        use crate::wasm::codec::Export;

        let contract = ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        };
        let mut module = WasmModule::default();
        let signature = module.intern_type(FuncType {
            params: Vec::new(),
            results: Vec::new(),
        });
        module.functions.push(DefinedFunction {
            type_idx: signature,
            name: None,
            locals: Vec::new(),
            body: Vec::new(),
        });
        for export_index in 0..24 {
            module.exports.push(Export {
                name: format!("export_{export_index:02}").into(),
                kind: ExportKind::Func,
                index: 0,
            });
        }
        validate_wasm_binary(&module.encode(), &contract)
            .expect("24 unique exports should validate cleanly");

        module.exports.push(Export {
            name: std::sync::Arc::from("export_07"),
            kind: ExportKind::Func,
            index: 0,
        });
        let error = validate_wasm_binary(&module.encode(), &contract)
            .expect_err("duplicate export name past inline limit must fail");
        assert!(error.message.contains("duplicate export name `export_07`"));
    }

    #[test]
    fn validator_rejects_multi_value_const_expr_and_huge_type_counts() {
        let contract = ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        };

        // Case 1: Global initializer pushing two values (`i32.const 1; f32.const 0.0; end`)
        // must be rejected as an extra constant-expression value.
        let bad_global_const: Vec<u8> = vec![
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00, // magic + version
            0x06, // Global section
            0x0B, // payload length = 11 bytes
            0x01, // 1 global
            0x7D, 0x00, // f32 immutable
            0x41, 0x01, // i32.const 1
            0x43, 0x00, 0x00, 0x00, 0x00, // f32.const 0.0 (extra value!)
            0x0B, // end
        ];
        let error = validate_wasm_binary(&bad_global_const, &contract)
            .expect_err("multi-value const expr pushing f32 after i32 must fail");
        assert!(error.message.contains("extra value"));

        // Case 2: Type section claiming `p_cnt = 0xFFFF_FFFF` must fail cleanly without OOM.
        let bad_type_param_count: Vec<u8> = vec![
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00, // magic + version
            0x01, // Type section
            0x07, // payload length = 7 bytes
            0x01, // 1 type
            0x60, // functype tag
            0xFF, 0xFF, 0xFF, 0xFF, 0x0F, // p_cnt = u32::MAX
        ];
        let err2 = validate_wasm_binary(&bad_type_param_count, &contract)
            .expect_err("malformed huge functype param count must fail cleanly");
        assert!(err2.message.contains("exceeds remaining bytes"));
    }

    #[test]
    fn validator_hardens_br_table_and_return_call_indirect() {
        let contract = ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        };

        // Case 1: `br_table` targeting two blocks with the same arity (1) but different types
        // (`i32` vs `i64`) must fail validation.
        let mut mismatch_br_table = WasmModule::default();
        let sig_i32 = mismatch_br_table.intern_type(FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I32],
        });
        mismatch_br_table.functions.push(DefinedFunction {
            type_idx: sig_i32,
            name: None,
            locals: Vec::new(),
            body: vec![
                Instruction::Block(BlockType::Val(ValType::I64)),
                Instruction::I32Const(7),
                Instruction::LocalGet(0),
                Instruction::BrTable {
                    labels: vec![0],
                    default: 1,
                },
                Instruction::End,
                Instruction::Drop,
                Instruction::I32Const(0),
            ],
        });
        let error = validate_wasm_binary(&mismatch_br_table.encode(), &contract)
            .expect_err("br_table with same arity but mismatched label types must fail");
        assert!(error.message.contains("type mismatch"));

        // Case 2: Malformed `br_table` claiming u32::MAX labels must fail cleanly without OOM.
        let huge_br_table: Vec<u8> = vec![
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00, // magic + version
            0x01, 0x04, 0x01, 0x60, 0x00, 0x00, // type () -> ()
            0x03, 0x02, 0x01, 0x00, // func 0 -> type 0
            0x0A, 0x0A, 0x01, // code section: 1 body
            0x08, 0x00, // body len = 8, 0 local groups
            0x0E, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x0B, // br_table u32::MAX ...
        ];
        let err2 = validate_wasm_binary(&huge_br_table, &contract)
            .expect_err("huge br_table label count must fail cleanly");
        assert!(err2.message.contains("exceeds remaining bytes"));

        // Case 3: `return_call_indirect` targeting an externref table must be rejected.
        let bad_rci: Vec<u8> = vec![
            0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00, // magic + version
            0x01, 0x04, 0x01, 0x60, 0x00, 0x00, // type 0: () -> ()
            0x03, 0x02, 0x01, 0x00, // func 0 -> type 0
            0x04, 0x04, 0x01, 0x6F, 0x00, 0x01, // table 0: externref, min 1
            0x0A, 0x09, 0x01, // code section: 1 body
            0x07, 0x00, // body len = 7, 0 local groups
            0x41, 0x00, // i32.const 0
            0x13, 0x00, 0x00, // return_call_indirect type=0 table=0
            0x0B, // end
        ];
        let err3 = validate_wasm_binary(&bad_rci, &contract)
            .expect_err("return_call_indirect on externref table must fail");
        assert!(err3.message.contains("funcref"));
    }

    #[test]
    fn validator_requires_exact_natural_alignment_for_atomic_ops() {
        use crate::wasm::atomics::{
            SUBOP_I32_ATOMIC_LOAD, SUBOP_I64_ATOMIC_RMW_CMPXCHG, SUBOP_MEMORY_ATOMIC_NOTIFY,
            SUBOP_MEMORY_ATOMIC_WAIT32, SUBOP_MEMORY_ATOMIC_WAIT64, atomic_instruction,
        };
        use crate::wasm::codec::module::{Limits, MemoryType};

        for is_memory64 in [false, true] {
            let addr_zero = if is_memory64 {
                Instruction::I64Const(0)
            } else {
                Instruction::I32Const(0)
            };
            let mut module = WasmModule::default();
            let function_type = module.intern_type(FuncType {
                params: Vec::new(),
                results: Vec::new(),
            });
            module.memories.push(MemoryType {
                limits: Limits {
                    min: 1,
                    max: Some(4),
                    is_memory64,
                    is_shared: true,
                },
            });
            module.functions.push(DefinedFunction {
                type_idx: function_type,
                name: None,
                locals: Vec::new(),
                body: vec![
                    addr_zero.clone(),
                    Instruction::I32Const(1),
                    atomic_instruction(SUBOP_MEMORY_ATOMIC_NOTIFY, Some(MemArg::new(4, 0))),
                    Instruction::Drop,
                    addr_zero.clone(),
                    Instruction::I32Const(0),
                    Instruction::I64Const(0),
                    atomic_instruction(SUBOP_MEMORY_ATOMIC_WAIT32, Some(MemArg::new(4, 0))),
                    Instruction::Drop,
                    addr_zero.clone(),
                    Instruction::I64Const(0),
                    Instruction::I64Const(0),
                    atomic_instruction(SUBOP_MEMORY_ATOMIC_WAIT64, Some(MemArg::new(8, 0))),
                    Instruction::Drop,
                    addr_zero.clone(),
                    atomic_instruction(SUBOP_I32_ATOMIC_LOAD, Some(MemArg::new(4, 0))),
                    Instruction::Drop,
                    addr_zero,
                    Instruction::I64Const(0),
                    Instruction::I64Const(1),
                    atomic_instruction(SUBOP_I64_ATOMIC_RMW_CMPXCHG, Some(MemArg::new(8, 0))),
                    Instruction::Drop,
                ],
            });
            let contract = ValidationContract {
                expect_memory64: is_memory64,
                expected_imports: Vec::new(),
            };
            validate_wasm_binary(&module.encode(), &contract)
                .expect("naturally aligned atomic ops must validate on wasm32 and wasm64");
        }

        // Negative cases: under-aligned i32.atomic.load (align=0, align=1),
        // under-aligned memory.atomic.wait64 (align=2), and over-aligned i32.atomic.load (align=3).
        for (label, body, expected_substring) in [
            (
                "i32.atomic.load align=0",
                vec![
                    Instruction::I32Const(0),
                    atomic_instruction(SUBOP_I32_ATOMIC_LOAD, Some(MemArg::new(1, 0))),
                    Instruction::Drop,
                ],
                "must equal natural alignment 2",
            ),
            (
                "i32.atomic.load align=1",
                vec![
                    Instruction::I32Const(0),
                    atomic_instruction(SUBOP_I32_ATOMIC_LOAD, Some(MemArg::new(2, 0))),
                    Instruction::Drop,
                ],
                "must equal natural alignment 2",
            ),
            (
                "memory.atomic.wait64 align=2",
                vec![
                    Instruction::I32Const(0),
                    Instruction::I64Const(0),
                    Instruction::I64Const(0),
                    atomic_instruction(SUBOP_MEMORY_ATOMIC_WAIT64, Some(MemArg::new(4, 0))),
                    Instruction::Drop,
                ],
                "must equal natural alignment 3",
            ),
            (
                "i32.atomic.load align=3",
                vec![
                    Instruction::I32Const(0),
                    atomic_instruction(SUBOP_I32_ATOMIC_LOAD, Some(MemArg::new(8, 0))),
                    Instruction::Drop,
                ],
                "exceeds natural alignment 2",
            ),
        ] {
            let mut invalid_module = WasmModule::default();
            let function_type = invalid_module.intern_type(FuncType {
                params: Vec::new(),
                results: Vec::new(),
            });
            invalid_module.memories.push(MemoryType {
                limits: Limits {
                    min: 1,
                    max: Some(4),
                    is_memory64: false,
                    is_shared: true,
                },
            });
            invalid_module.functions.push(DefinedFunction {
                type_idx: function_type,
                name: None,
                locals: Vec::new(),
                body,
            });
            let error = validate_wasm_binary(
                &invalid_module.encode(),
                &ValidationContract {
                    expect_memory64: false,
                    expected_imports: Vec::new(),
                },
            )
            .expect_err(label);
            assert!(
                error.message.contains(expected_substring),
                "{label}: expected `{expected_substring}`, got `{}`",
                error.message
            );
        }
    }
}
