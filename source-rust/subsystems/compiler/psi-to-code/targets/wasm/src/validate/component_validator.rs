// Support validator in `wasm::validate` for WebAssembly Component Model binaries
// (`\0asm\x0d\x00\x01\x00`), their index spaces, import contracts, and embedded core modules.

use crate::wasm::validate::validator::{
    ExpectedWasmImport, ValidationContract, ValidationError, validate_wasm_binary,
};

#[derive(Debug, Clone, Default)]
pub struct ComponentValidationContract {
    pub expect_memory64: bool,
    pub expected_core_imports: Vec<ExpectedWasmImport>, // Enforced on the main embedded core module (not shim/fixup helpers).
    pub allowed_component_imports: Vec<std::sync::Arc<str>>,
    pub require_exact_component_imports: bool, // When true, component imports must match `allowed_component_imports` with no extras or omissions.
}

#[derive(Default)]
struct ComponentIndexSpaces {
    core_modules: u32,
    core_instances: u32,
    core_types: u32,
    core_funcs: u32,
    core_tables: u32,
    core_memories: u32,
    core_globals: u32,
    components: u32,
    comp_instances: u32,
    comp_types: u32,
    comp_funcs: u32,
    comp_values: u32,
}

pub fn validate_wasm_component_binary(
    bytes: &[u8],
    contract: &ComponentValidationContract,
) -> Result<(), ValidationError> {
    if bytes.len() < 8 {
        return Err(ValidationError::new(
            0,
            "component binary shorter than 8-byte Wasm component header",
        ));
    }
    if &bytes[0..8] != b"\0asm\x0d\x00\x01\x00" {
        return Err(ValidationError::new(
            0,
            "invalid component header (expected \\0asm\\x0d\\x00\\x01\\x00)",
        ));
    }

    let mut reader = Reader::new(bytes, 8);
    let mut spaces = ComponentIndexSpaces::default();
    let mut seen_component_imports = Vec::<&str>::new();
    let mut core_modules_raw = Vec::<(usize, &[u8])>::new();
    let allowed_imports_sorted: Vec<&str> = if contract.require_exact_component_imports {
        let mut sorted: Vec<&str> = contract
            .allowed_component_imports
            .iter()
            .map(AsRef::as_ref)
            .collect();
        sorted.sort_unstable();
        sorted
    } else {
        Vec::new()
    };

    while !reader.is_eof() {
        let sec_offset = reader.position;
        let sec_id = reader.read_u8()?;
        let sec_len = reader.read_u32_leb()? as usize;
        let sec_end = reader
            .position
            .checked_add(sec_len)
            .ok_or_else(|| ValidationError::new(sec_offset, "component section length overflow"))?;
        if sec_end > bytes.len() {
            return Err(ValidationError::new(
                sec_offset,
                format!(
                    "component section {sec_id} extends past EOF ({sec_end} > {})",
                    bytes.len()
                ),
            ));
        }

        let mut sr = Reader::new(&bytes[..sec_end], reader.position);
        match sec_id {
            0 => {
                // Custom section: must begin with a valid UTF-8 name.
                let _name = sr.read_name()?;
            }
            1 => {
                // CoreModule: raw core Wasm module spanning the entire section payload.
                core_modules_raw.push((reader.position, &bytes[reader.position..sec_end]));
                spaces.core_modules += 1;
            }
            2 => {
                let count = sr.read_u32_leb()?;
                for _ in 0..count {
                    validate_core_instance(&mut sr, &mut spaces)?;
                }
            }
            3 => {
                // CoreType section: skip after counting entries (each entry validated structurally).
                let count = sr.read_u32_leb()?;
                for _ in 0..count {
                    validate_core_type(&mut sr)?;
                    spaces.core_types += 1;
                }
            }
            4 => {
                // Nested Component section (rare; validate inner header).
                let inner = &bytes[reader.position..sec_end];
                if inner.len() < 8 || &inner[0..8] != b"\0asm\x0d\x00\x01\x00" {
                    return Err(ValidationError::new(
                        reader.position,
                        "nested component lacks \\0asm\\x0d\\x00\\x01\\x00 header",
                    ));
                }
                spaces.components += 1;
                sr.position = sec_end;
            }
            5 => {
                let count = sr.read_u32_leb()?;
                for _ in 0..count {
                    validate_comp_instance(&mut sr, &mut spaces)?;
                }
            }
            6 => {
                let count = sr.read_u32_leb()?;
                for _ in 0..count {
                    validate_alias(&mut sr, &mut spaces)?;
                }
            }
            7 => {
                let count = sr.read_u32_leb()?;
                for _ in 0..count {
                    validate_comp_type(&mut sr, &spaces)?;
                    spaces.comp_types += 1;
                }
            }
            8 => {
                let count = sr.read_u32_leb()?;
                for _ in 0..count {
                    validate_canon(&mut sr, &mut spaces)?;
                }
            }
            9 => {
                let func_idx = sr.read_u32_leb()?;
                if func_idx >= spaces.comp_funcs {
                    return Err(ValidationError::new(
                        sr.position,
                        format!("component start func {func_idx} out of bounds"),
                    ));
                }
                let argc = sr.read_u32_leb()?;
                for _ in 0..argc {
                    let value_index = sr.read_u32_leb()?;
                    if value_index >= spaces.comp_values {
                        return Err(ValidationError::new(
                            sr.position,
                            "component start arg value out of bounds",
                        ));
                    }
                }
                let results = sr.read_u32_leb()?;
                spaces.comp_values += results;
            }
            10 => {
                let count = sr.read_u32_leb()?;
                for _ in 0..count {
                    let imp_name = sr.read_extern_name()?;
                    seen_component_imports.push(imp_name);
                    if contract.require_exact_component_imports
                        && allowed_imports_sorted.binary_search(&imp_name).is_err()
                    {
                        return Err(ValidationError::new(
                            sr.position,
                            format!(
                                "ambient or un-admitted component import `{imp_name}` violates zero-ambient-import contract"
                            ),
                        ));
                    }
                    validate_extern_desc(&mut sr, &mut spaces, true)?;
                }
            }
            11 => {
                let count = sr.read_u32_leb()?;
                for _ in 0..count {
                    let _exp_name = sr.read_extern_name()?;
                    let kind = validate_extern_kind_index(&mut sr, &spaces)?;
                    let has_opt_type = sr.read_u8()?;
                    match has_opt_type {
                        0x00 => {}
                        0x01 => {
                            validate_extern_desc_no_inc(&mut sr, &spaces)?;
                        }
                        other => {
                            return Err(ValidationError::new(
                                sr.position,
                                format!("invalid component export type flag 0x{other:02x}"),
                            ));
                        }
                    }
                    // Exporting an item introduces its alias in the corresponding component index space.
                    inc_component_kind(&mut spaces, kind);
                }
            }
            other => {
                return Err(ValidationError::new(
                    sec_offset,
                    format!("unknown component section id {other}"),
                ));
            }
        }

        if sec_id != 0 && sec_id != 1 && sec_id != 4 && sr.position != sec_end {
            return Err(ValidationError::new(
                sr.position,
                format!(
                    "component section {sec_id} size mismatch (stopped at {}, section ends at {sec_end})",
                    sr.position
                ),
            ));
        }
        reader.position = sec_end;
    }

    if core_modules_raw.is_empty() {
        return Err(ValidationError::new(
            0,
            "component binary contains no CoreModule section",
        ));
    }

    // Recursively validate every embedded CoreModule.
    // Identify helper shim/fixup modules (`extract_helper_module_imports` returns `Some`)
    // vs the main compiled core module (`None`), enforcing exact expected imports on main.
    for (module_index, (module_offset, mod_bytes)) in core_modules_raw.iter().enumerate() {
        let mod_contract = if let Some(helper_imports) = extract_helper_module_imports(mod_bytes) {
            ValidationContract {
                expect_memory64: false,
                expected_imports: helper_imports,
            }
        } else {
            ValidationContract {
                expect_memory64: contract.expect_memory64,
                expected_imports: contract.expected_core_imports.clone(),
            }
        };
        validate_wasm_binary(mod_bytes, &mod_contract).map_err(|error| {
            ValidationError::new(
                *module_offset + error.offset,
                format!(
                    "embedded core module #{module_index} invalid: {}",
                    error.message
                ),
            )
        })?;
    }

    if contract.require_exact_component_imports {
        seen_component_imports.sort_unstable();
        seen_component_imports.dedup();
        for allowed in &contract.allowed_component_imports {
            if seen_component_imports
                .binary_search(&allowed.as_ref())
                .is_err()
            {
                return Err(ValidationError::new(
                    bytes.len(),
                    format!(
                        "expected component import `{allowed}` missing from ComponentImport section"
                    ),
                ));
            }
        }
    }

    Ok(())
}

fn extract_helper_module_imports(bytes: &[u8]) -> Option<Vec<ExpectedWasmImport>> {
    // Returns `Some(expected_imports)` ONLY for component-generated shim (`$imports` table,
    // zero imports) or fixup (all imports strictly from module `"mod"`) helper core modules.
    if bytes.len() < 8 || &bytes[0..8] != b"\0asm\x01\0\0\0" {
        return None;
    }
    let mut reader = Reader::new(bytes, 8);
    let mut types = Vec::<(
        Vec<crate::wasm::codec::ValType>,
        Vec<crate::wasm::codec::ValType>,
    )>::new();
    let mut out = Vec::new();
    let mut saw_any_import = false;
    let mut exports_shim_table = false;
    while !reader.is_eof() {
        let sec_id = reader.read_u8().ok()?;
        let sec_len = reader.read_u32_leb().ok()? as usize;
        let sec_end = reader.position.checked_add(sec_len)?;
        if sec_end > bytes.len() {
            return None;
        }
        let mut sr = Reader::new(&bytes[..sec_end], reader.position);
        match sec_id {
            1 => {
                let count = sr.read_u32_leb().ok()?;
                for _ in 0..count {
                    if sr.read_u8().ok()? != 0x60 {
                        return None;
                    }
                    let pc = sr.read_u32_leb().ok()?;
                    let mut ps = Vec::with_capacity(pc as usize);
                    for _ in 0..pc {
                        ps.push(byte_to_val_type(sr.read_u8().ok()?)?);
                    }
                    let rc = sr.read_u32_leb().ok()?;
                    let mut rs = Vec::with_capacity(rc as usize);
                    for _ in 0..rc {
                        rs.push(byte_to_val_type(sr.read_u8().ok()?)?);
                    }
                    types.push((ps, rs));
                }
            }
            2 => {
                let count = sr.read_u32_leb().ok()?;
                saw_any_import = count > 0;
                for _ in 0..count {
                    let mod_name = sr.read_name().ok()?;
                    let field_name = sr.read_name().ok()?;
                    let kind = sr.read_u8().ok()?;
                    if mod_name != "mod" {
                        return None;
                    }
                    match kind {
                        0x00 => {
                            let tidx = sr.read_u32_leb().ok()? as usize;
                            let (params, results) = types.get(tidx)?.clone();
                            out.push(ExpectedWasmImport {
                                module: std::sync::Arc::from(mod_name),
                                name: std::sync::Arc::from(field_name),
                                params,
                                results,
                            });
                        }
                        0x01 => {
                            let _reftype = sr.read_u8().ok()?;
                            let flags = sr.read_u8().ok()?;
                            let _min = sr.read_u32_leb().ok()?;
                            if flags & 0x01 != 0 {
                                let _max = sr.read_u32_leb().ok()?;
                            }
                        }
                        0x02 => {
                            let flags = sr.read_u8().ok()?;
                            let _min = sr.read_u32_leb().ok()?;
                            if flags & 0x01 != 0 {
                                let _max = sr.read_u32_leb().ok()?;
                            }
                        }
                        _ => return None,
                    }
                }
            }
            7 => {
                let count = sr.read_u32_leb().ok()?;
                for _ in 0..count {
                    let exp_name = sr.read_name().ok()?;
                    let kind = sr.read_u8().ok()?;
                    let _idx = sr.read_u32_leb().ok()?;
                    if exp_name == "$imports" && kind == 0x01 {
                        exports_shim_table = true;
                    }
                }
            }
            _ => {}
        }
        reader.position = sec_end;
    }
    if saw_any_import || exports_shim_table {
        Some(out)
    } else {
        None
    }
}

fn byte_to_val_type(byte: u8) -> Option<crate::wasm::codec::ValType> {
    match byte {
        0x7F => Some(crate::wasm::codec::ValType::I32),
        0x7E => Some(crate::wasm::codec::ValType::I64),
        0x7D => Some(crate::wasm::codec::ValType::F32),
        0x7C => Some(crate::wasm::codec::ValType::F64),
        0x7B => Some(crate::wasm::codec::ValType::V128),
        0x70 => Some(crate::wasm::codec::ValType::FuncRef),
        0x6F => Some(crate::wasm::codec::ValType::ExternRef),
        _ => None,
    }
}

fn validate_core_instance(
    sr: &mut Reader<'_>,
    spaces: &mut ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    let tag = sr.read_u8()?;
    match tag {
        0x00 => {
            let module_idx = sr.read_u32_leb()?;
            if module_idx >= spaces.core_modules {
                return Err(ValidationError::new(
                    sr.position,
                    format!("core instantiate module_idx {module_idx} out of bounds"),
                ));
            }
            let argc = sr.read_u32_leb()?;
            for _ in 0..argc {
                let _name = sr.read_name()?;
                let kind = sr.read_u8()?;
                if kind != 0x12 {
                    return Err(ValidationError::new(
                        sr.position,
                        format!("invalid core instantiate arg kind 0x{kind:02x}"),
                    ));
                }
                let inst_idx = sr.read_u32_leb()?;
                if inst_idx >= spaces.core_instances {
                    return Err(ValidationError::new(
                        sr.position,
                        format!("core instantiate arg instance {inst_idx} out of bounds"),
                    ));
                }
            }
        }
        0x01 => {
            let count = sr.read_u32_leb()?;
            for _ in 0..count {
                let _name = sr.read_name()?;
                let kind = sr.read_u8()?;
                let core_index = sr.read_u32_leb()?;
                check_core_index(sr.position, kind, core_index, spaces)?;
            }
        }
        other => {
            return Err(ValidationError::new(
                sr.position,
                format!("invalid core instance tag 0x{other:02x}"),
            ));
        }
    }
    spaces.core_instances += 1;
    Ok(())
}

fn check_core_index(
    position: usize,
    kind: u8,
    external_index: u32,
    spaces: &ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    let limit = match kind {
        0x00 => spaces.core_funcs,
        0x01 => spaces.core_tables,
        0x02 => spaces.core_memories,
        0x03 => spaces.core_globals,
        _ => {
            return Err(ValidationError::new(
                position,
                format!("invalid core external kind 0x{kind:02x}"),
            ));
        }
    };
    if external_index >= limit {
        return Err(ValidationError::new(
            position,
            format!(
                "core external index {external_index} out of bounds for kind 0x{kind:02x} (limit {limit})"
            ),
        ));
    }
    Ok(())
}

fn inc_core_kind(
    position: usize,
    kind: u8,
    spaces: &mut ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    match kind {
        0x00 => spaces.core_funcs += 1,
        0x01 => spaces.core_tables += 1,
        0x02 => spaces.core_memories += 1,
        0x03 => spaces.core_globals += 1,
        _ => {
            return Err(ValidationError::new(
                position,
                format!("invalid core external kind 0x{kind:02x}"),
            ));
        }
    }
    Ok(())
}

fn validate_core_type(sr: &mut Reader<'_>) -> Result<(), ValidationError> {
    let tag = sr.read_u8()?;
    match tag {
        0x60 => {
            let pc = sr.read_u32_leb()?;
            for _ in 0..pc {
                let _ = sr.read_u8()?;
            }
            let rc = sr.read_u32_leb()?;
            for _ in 0..rc {
                let _ = sr.read_u8()?;
            }
        }
        0x50 => {
            // Core module type declaration list:
            let count = sr.read_u32_leb()?;
            for _ in 0..count {
                let declaration_tag = sr.read_u8()?;
                match declaration_tag {
                    0x00 => {
                        // Import decl:
                        let _m = sr.read_name()?;
                        let _n = sr.read_name()?;
                        skip_core_import_desc(sr)?;
                    }
                    0x01 => validate_core_type(sr)?,
                    0x02 => {
                        let _sort = sr.read_u8()?;
                        let _c = sr.read_u32_leb()?;
                        let _i = sr.read_u32_leb()?;
                    }
                    0x03 => {
                        let _n = sr.read_name()?;
                        skip_core_import_desc(sr)?;
                    }
                    other => {
                        return Err(ValidationError::new(
                            sr.position,
                            format!("invalid core module type decl tag 0x{other:02x}"),
                        ));
                    }
                }
            }
        }
        other => {
            return Err(ValidationError::new(
                sr.position,
                format!("invalid core type tag 0x{other:02x}"),
            ));
        }
    }
    Ok(())
}

fn skip_core_import_desc(sr: &mut Reader<'_>) -> Result<(), ValidationError> {
    let kind = sr.read_u8()?;
    match kind {
        0x00 => {
            let _ = sr.read_u32_leb()?;
        }
        0x01 => {
            let _ = sr.read_u8()?;
            skip_core_limits(sr)?;
        }
        0x02 => skip_core_limits(sr)?,
        0x03 => {
            let _ = sr.read_u8()?;
            let _ = sr.read_u8()?;
        }
        other => {
            return Err(ValidationError::new(
                sr.position,
                format!("invalid core import desc 0x{other:02x}"),
            ));
        }
    }
    Ok(())
}

fn skip_core_limits(sr: &mut Reader<'_>) -> Result<(), ValidationError> {
    let flags = sr.read_u8()?;
    let _ = sr.read_u32_leb()?;
    if flags & 0x01 != 0 {
        let _ = sr.read_u32_leb()?;
    }
    Ok(())
}

fn validate_comp_instance(
    sr: &mut Reader<'_>,
    spaces: &mut ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    let tag = sr.read_u8()?;
    match tag {
        0x00 => {
            let comp_index = sr.read_u32_leb()?;
            if comp_index >= spaces.components {
                return Err(ValidationError::new(
                    sr.position,
                    "component index out of bounds",
                ));
            }
            let argc = sr.read_u32_leb()?;
            for _ in 0..argc {
                let _name = sr.read_name()?;
                let _kind = validate_extern_kind_index(sr, spaces)?;
            }
        }
        0x01 => {
            let count = sr.read_u32_leb()?;
            for _ in 0..count {
                let _name = sr.read_extern_name()?;
                let _kind = validate_extern_kind_index(sr, spaces)?;
            }
        }
        other => {
            return Err(ValidationError::new(
                sr.position,
                format!("invalid component instance tag 0x{other:02x}"),
            ));
        }
    }
    spaces.comp_instances += 1;
    Ok(())
}

fn validate_alias(
    sr: &mut Reader<'_>,
    spaces: &mut ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    let sort = sr.read_u8()?;
    if sort == 0x00 {
        let core_sort = sr.read_u8()?;
        let target = sr.read_u8()?;
        if target != 0x01 {
            return Err(ValidationError::new(
                sr.position,
                format!("unexpected core alias target 0x{target:02x}"),
            ));
        }
        let inst_idx = sr.read_u32_leb()?;
        if inst_idx >= spaces.core_instances {
            return Err(ValidationError::new(
                sr.position,
                format!("core alias instance {inst_idx} out of bounds"),
            ));
        }
        let _name = sr.read_name()?;
        inc_core_kind(sr.position, core_sort, spaces)?;
        return Ok(());
    }

    let comp_sort = sort;
    let target = sr.read_u8()?;
    match target {
        0x00 => {
            let inst_idx = sr.read_u32_leb()?;
            if inst_idx >= spaces.comp_instances {
                return Err(ValidationError::new(
                    sr.position,
                    format!("component alias instance {inst_idx} out of bounds"),
                ));
            }
            let _name = sr.read_name()?;
            inc_comp_sort(sr.position, comp_sort, spaces)?;
        }
        0x02 => {
            let _count = sr.read_u32_leb()?;
            let _idx = sr.read_u32_leb()?;
            inc_comp_sort(sr.position, comp_sort, spaces)?;
        }
        other => {
            return Err(ValidationError::new(
                sr.position,
                format!("invalid component alias target 0x{other:02x}"),
            ));
        }
    }
    Ok(())
}

fn inc_comp_sort(
    position: usize,
    sort: u8,
    spaces: &mut ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    match sort {
        0x01 => spaces.comp_funcs += 1,
        0x02 => spaces.comp_values += 1,
        0x03 => spaces.comp_types += 1,
        0x04 => spaces.components += 1,
        0x05 => spaces.comp_instances += 1,
        _ => {
            return Err(ValidationError::new(
                position,
                format!("invalid component sort 0x{sort:02x}"),
            ));
        }
    }
    Ok(())
}

fn validate_comp_type(
    sr: &mut Reader<'_>,
    spaces: &ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    let tag = sr.read_u8()?;
    match tag {
        // Primitive defined types (`bool` .. `string`)
        0x73..=0x7f => {}
        // Defined types
        0x72 => {
            let count = sr.read_u32_leb()?;
            for _ in 0..count {
                let _name = sr.read_name()?;
                validate_comp_valtype(sr, spaces)?;
            }
        }
        0x71 => {
            let count = sr.read_u32_leb()?;
            for _ in 0..count {
                let _name = sr.read_name()?;
                if sr.read_u8()? == 0x01 {
                    validate_comp_valtype(sr, spaces)?;
                }
                let has_ref = sr.read_u8()?;
                if has_ref == 0x01 {
                    let _ = sr.read_u32_leb()?;
                }
            }
        }
        0x70 => validate_comp_valtype(sr, spaces)?,
        0x6f => {
            let count = sr.read_u32_leb()?;
            for _ in 0..count {
                validate_comp_valtype(sr, spaces)?;
            }
        }
        0x6e | 0x6d => {
            let count = sr.read_u32_leb()?;
            for _ in 0..count {
                let _name = sr.read_name()?;
            }
        }
        0x6b => validate_comp_valtype(sr, spaces)?,
        0x6a => {
            if sr.read_u8()? == 0x01 {
                validate_comp_valtype(sr, spaces)?;
            }
            if sr.read_u8()? == 0x01 {
                validate_comp_valtype(sr, spaces)?;
            }
        }
        0x69 | 0x68 => {
            let tidx = sr.read_u32_leb()?;
            if tidx >= spaces.comp_types {
                return Err(ValidationError::new(
                    sr.position,
                    format!("own/borrow resource type {tidx} out of bounds"),
                ));
            }
        }
        0x40 => {
            // Component Func type
            let pc = sr.read_u32_leb()?;
            for _ in 0..pc {
                let _name = sr.read_name()?;
                validate_comp_valtype(sr, spaces)?;
            }
            match sr.read_u8()? {
                0x00 => validate_comp_valtype(sr, spaces)?,
                0x01 => {
                    let rc = sr.read_u32_leb()?;
                    for _ in 0..rc {
                        let _name = sr.read_name()?;
                        validate_comp_valtype(sr, spaces)?;
                    }
                }
                other => {
                    return Err(ValidationError::new(
                        sr.position,
                        format!("invalid component func result tag 0x{other:02x}"),
                    ));
                }
            }
        }
        0x42 => {
            // Component Instance type has an isolated type index space starting at 0.
            let mut local_types = 0u32;
            let count = sr.read_u32_leb()?;
            for _ in 0..count {
                let declaration = sr.read_u8()?;
                match declaration {
                    0x00 => validate_core_type(sr)?,
                    0x01 => {
                        let sub = ComponentIndexSpaces {
                            comp_types: local_types,
                            ..ComponentIndexSpaces::default()
                        };
                        validate_comp_type(sr, &sub)?;
                        local_types += 1;
                    }
                    0x02 => {
                        let sort = sr.read_u8()?;
                        if sort == 0x00 {
                            let _core_sort = sr.read_u8()?;
                        }
                        let target = sr.read_u8()?;
                        match target {
                            0x00 | 0x01 => {
                                let _inst = sr.read_u32_leb()?;
                                let _name = sr.read_name()?;
                            }
                            0x02 => {
                                let _c = sr.read_u32_leb()?;
                                let target_index = sr.read_u32_leb()?;
                                if sort == 0x03 && target_index >= spaces.comp_types {
                                    return Err(ValidationError::new(
                                        sr.position,
                                        format!("outer type alias {target_index} out of bounds"),
                                    ));
                                }
                            }
                            other => {
                                return Err(ValidationError::new(
                                    sr.position,
                                    format!("invalid instance type alias target 0x{other:02x}"),
                                ));
                            }
                        }
                        if sort == 0x03 {
                            local_types += 1;
                        }
                    }
                    0x04 => {
                        let _name = sr.read_extern_name()?;
                        let mut sub = ComponentIndexSpaces {
                            comp_types: local_types,
                            ..ComponentIndexSpaces::default()
                        };
                        let extern_kind = validate_extern_desc_allow_eq(sr, &mut sub)?;
                        if matches!(extern_kind, CompKind::Type) {
                            local_types += 1;
                        }
                    }
                    other => {
                        return Err(ValidationError::new(
                            sr.position,
                            format!("invalid component instance type decl 0x{other:02x}"),
                        ));
                    }
                }
            }
        }
        0x3f => {
            // Resource type
            let rep = sr.read_u8()?;
            if rep != 0x7f {
                return Err(ValidationError::new(sr.position, "invalid resource rep"));
            }
            if sr.read_u8()? == 0x01 {
                let _dtor = sr.read_u32_leb()?;
            }
        }
        other => {
            return Err(ValidationError::new(
                sr.position,
                format!("unsupported component type tag 0x{other:02x}"),
            ));
        }
    }
    Ok(())
}

fn validate_comp_valtype(
    sr: &mut Reader<'_>,
    spaces: &ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    let tag_byte = sr.peek_u8()?;
    if (0x73..=0x7f).contains(&tag_byte) {
        let _ = sr.read_u8()?;
        Ok(())
    } else {
        let raw = sr.read_i64_leb()?;
        if raw < 0 || raw >= i64::from(spaces.comp_types) {
            return Err(ValidationError::new(
                sr.position,
                format!(
                    "component valtype type index {raw} out of bounds ({})",
                    spaces.comp_types
                ),
            ));
        }
        Ok(())
    }
}

fn validate_canon(
    sr: &mut Reader<'_>,
    spaces: &mut ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    let tag = sr.read_u8()?;
    match tag {
        0x00 => {
            if sr.read_u8()? != 0x00 {
                return Err(ValidationError::new(
                    sr.position,
                    "invalid canon lift subtag",
                ));
            }
            let core_fn = sr.read_u32_leb()?;
            if core_fn >= spaces.core_funcs {
                return Err(ValidationError::new(
                    sr.position,
                    format!("canon lift core_func {core_fn} out of bounds"),
                ));
            }
            let optc = sr.read_u32_leb()?;
            for _ in 0..optc {
                validate_canon_opt(sr, spaces)?;
            }
            let ty = sr.read_u32_leb()?;
            if ty >= spaces.comp_types {
                return Err(ValidationError::new(
                    sr.position,
                    format!("canon lift type {ty} out of bounds"),
                ));
            }
            spaces.comp_funcs += 1;
        }
        0x01 => {
            if sr.read_u8()? != 0x00 {
                return Err(ValidationError::new(
                    sr.position,
                    "invalid canon lower subtag",
                ));
            }
            let comp_fn = sr.read_u32_leb()?;
            if comp_fn >= spaces.comp_funcs {
                return Err(ValidationError::new(
                    sr.position,
                    format!("canon lower func {comp_fn} out of bounds"),
                ));
            }
            let optc = sr.read_u32_leb()?;
            for _ in 0..optc {
                validate_canon_opt(sr, spaces)?;
            }
            spaces.core_funcs += 1;
        }
        0x02..=0x04 => {
            let res_ty = sr.read_u32_leb()?;
            if res_ty >= spaces.comp_types {
                return Err(ValidationError::new(
                    sr.position,
                    format!("canon resource type {res_ty} out of bounds"),
                ));
            }
            spaces.core_funcs += 1;
        }
        other => {
            return Err(ValidationError::new(
                sr.position,
                format!("invalid canonical section op 0x{other:02x}"),
            ));
        }
    }
    Ok(())
}

fn validate_canon_opt(
    sr: &mut Reader<'_>,
    spaces: &ComponentIndexSpaces,
) -> Result<(), ValidationError> {
    match sr.read_u8()? {
        0x00..=0x02 | 0x06 => Ok(()),
        0x03 => {
            let memory = sr.read_u32_leb()?;
            if memory >= spaces.core_memories {
                return Err(ValidationError::new(
                    sr.position,
                    "canon opt memory out of bounds",
                ));
            }
            Ok(())
        }
        0x04 | 0x05 => {
            let fn_idx = sr.read_u32_leb()?;
            if fn_idx >= spaces.core_funcs {
                return Err(ValidationError::new(
                    sr.position,
                    "canon opt func out of bounds",
                ));
            }
            Ok(())
        }
        other => Err(ValidationError::new(
            sr.position,
            format!("invalid canonical option 0x{other:02x}"),
        )),
    }
}

#[derive(Clone, Copy)]
enum CompKind {
    CoreModule,
    Func,
    Value,
    Type,
    Component,
    Instance,
}

fn inc_component_kind(spaces: &mut ComponentIndexSpaces, kind: CompKind) {
    match kind {
        CompKind::CoreModule => spaces.core_modules += 1,
        CompKind::Func => spaces.comp_funcs += 1,
        CompKind::Value => spaces.comp_values += 1,
        CompKind::Type => spaces.comp_types += 1,
        CompKind::Component => spaces.components += 1,
        CompKind::Instance => spaces.comp_instances += 1,
    }
}

fn validate_extern_desc(
    sr: &mut Reader<'_>,
    spaces: &mut ComponentIndexSpaces,
    increment: bool,
) -> Result<CompKind, ValidationError> {
    let kind = validate_extern_desc_no_inc(sr, spaces)?;
    if increment {
        inc_component_kind(spaces, kind);
    }
    Ok(kind)
}

fn validate_extern_desc_allow_eq(
    sr: &mut Reader<'_>,
    spaces: &mut ComponentIndexSpaces,
) -> Result<CompKind, ValidationError> {
    validate_extern_desc_no_inc(sr, spaces)
}

fn validate_extern_desc_no_inc(
    sr: &mut Reader<'_>,
    spaces: &ComponentIndexSpaces,
) -> Result<CompKind, ValidationError> {
    let tag = sr.read_u8()?;
    match tag {
        0x00 => {
            if sr.read_u8()? != 0x11 {
                return Err(ValidationError::new(
                    sr.position,
                    "invalid core module extern desc",
                ));
            }
            let _tidx = sr.read_u32_leb()?;
            Ok(CompKind::CoreModule)
        }
        0x01 => {
            let tidx = sr.read_u32_leb()?;
            if tidx >= spaces.comp_types {
                return Err(ValidationError::new(
                    sr.position,
                    "extern func type out of bounds",
                ));
            }
            Ok(CompKind::Func)
        }
        0x02 => {
            validate_comp_valtype(sr, spaces)?;
            Ok(CompKind::Value)
        }
        0x03 => {
            let bound = sr.read_u8()?;
            match bound {
                0x00 => {
                    let tidx = sr.read_u32_leb()?;
                    if tidx >= spaces.comp_types {
                        return Err(ValidationError::new(
                            sr.position,
                            "extern eq type out of bounds",
                        ));
                    }
                }
                0x01 => {}
                other => {
                    return Err(ValidationError::new(
                        sr.position,
                        format!("invalid type bound 0x{other:02x}"),
                    ));
                }
            }
            Ok(CompKind::Type)
        }
        0x04 => {
            let tidx = sr.read_u32_leb()?;
            if tidx >= spaces.comp_types {
                return Err(ValidationError::new(
                    sr.position,
                    "extern component type out of bounds",
                ));
            }
            Ok(CompKind::Component)
        }
        0x05 => {
            let tidx = sr.read_u32_leb()?;
            if tidx >= spaces.comp_types {
                return Err(ValidationError::new(
                    sr.position,
                    "extern instance type out of bounds",
                ));
            }
            Ok(CompKind::Instance)
        }
        other => Err(ValidationError::new(
            sr.position,
            format!("invalid component extern desc tag 0x{other:02x}"),
        )),
    }
}

fn validate_extern_kind_index(
    sr: &mut Reader<'_>,
    spaces: &ComponentIndexSpaces,
) -> Result<CompKind, ValidationError> {
    let sort = sr.read_u8()?;
    let kind = match sort {
        0x00 => {
            let core_sort = sr.read_u8()?;
            if core_sort != 0x11 {
                return Err(ValidationError::new(
                    sr.position,
                    "expected core module extern kind",
                ));
            }
            CompKind::CoreModule
        }
        0x01 => CompKind::Func,
        0x02 => CompKind::Value,
        0x03 => CompKind::Type,
        0x04 => CompKind::Component,
        0x05 => CompKind::Instance,
        other => {
            return Err(ValidationError::new(
                sr.position,
                format!("invalid component extern kind 0x{other:02x}"),
            ));
        }
    };
    let extern_index = sr.read_u32_leb()?;
    let limit = match kind {
        CompKind::CoreModule => spaces.core_modules,
        CompKind::Func => spaces.comp_funcs,
        CompKind::Value => spaces.comp_values,
        CompKind::Type => spaces.comp_types,
        CompKind::Component => spaces.components,
        CompKind::Instance => spaces.comp_instances,
    };
    if extern_index >= limit {
        return Err(ValidationError::new(
            sr.position,
            format!("component extern index {extern_index} out of bounds (limit {limit})"),
        ));
    }
    Ok(kind)
}

struct Reader<'a> {
    data: &'a [u8],
    position: usize,
}

impl<'a> Reader<'a> {
    fn new(data: &'a [u8], position: usize) -> Self {
        Self { data, position }
    }

    fn is_eof(&self) -> bool {
        self.position >= self.data.len()
    }

    fn peek_u8(&self) -> Result<u8, ValidationError> {
        self.data
            .get(self.position)
            .copied()
            .ok_or_else(|| ValidationError::new(self.position, "unexpected EOF"))
    }

    fn read_u8(&mut self) -> Result<u8, ValidationError> {
        let byte = self.peek_u8()?;
        self.position += 1;
        Ok(byte)
    }

    #[inline]
    fn read_u32_leb(&mut self) -> Result<u32, ValidationError> {
        let first = self.read_u8()?;
        if first < 0x80 {
            return Ok(u32::from(first));
        }
        let mut result = u32::from(first & 0x7f);
        let mut shift = 7u32;
        for _ in 1..5 {
            let byte = self.read_u8()?;
            result |= u32::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Ok(result);
            }
            shift += 7;
        }
        Err(ValidationError::new(self.position, "malformed u32 LEB128"))
    }

    fn read_i64_leb(&mut self) -> Result<i64, ValidationError> {
        let mut result = 0i64;
        let mut shift = 0u32;
        let mut byte = 0u8;
        for _ in 0..10 {
            byte = self.read_u8()?;
            result |= i64::from(byte & 0x7f) << shift;
            shift += 7;
            if byte & 0x80 == 0 {
                if shift < 64 && (byte & 0x40) != 0 {
                    result |= !0i64 << shift;
                }
                return Ok(result);
            }
        }
        let _ = byte;
        Err(ValidationError::new(self.position, "malformed i64 LEB128"))
    }

    fn read_name(&mut self) -> Result<&'a str, ValidationError> {
        let len = self.read_u32_leb()? as usize;
        let end = self
            .position
            .checked_add(len)
            .ok_or_else(|| ValidationError::new(self.position, "string length overflow"))?;
        if end > self.data.len() {
            return Err(ValidationError::new(
                self.position,
                "string extends past section end",
            ));
        }
        let text = std::str::from_utf8(&self.data[self.position..end])
            .map_err(|_| ValidationError::new(self.position, "invalid UTF-8 in component name"))?;
        self.position = end;
        Ok(text)
    }

    fn read_extern_name(&mut self) -> Result<&'a str, ValidationError> {
        let tag = self.read_u8()?;
        if tag != 0x00 && tag != 0x01 {
            return Err(ValidationError::new(
                self.position,
                format!("invalid component extern name tag 0x{tag:02x}"),
            ));
        }
        self.read_name()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wasm::codec::WasmModule;
    use crate::wasm::component::model::{
        ComponentBuilder, ComponentFuncType, ComponentImportDef, ComponentPrimType,
        ComponentTypeDef, ComponentValType, ExternDesc, ExternName,
    };

    #[test]
    fn component_validator_enforces_zero_ambient_imports_and_core_module_presence() {
        let mut comp = ComponentBuilder::new();
        let function_type = comp.push_type(ComponentTypeDef::Func(ComponentFuncType {
            params: vec![(
                std::sync::Arc::from("code"),
                ComponentValType::Primitive(ComponentPrimType::U32),
            )],
            result: None,
        }));
        comp.push_import(ComponentImportDef {
            name: ExternName::kebab("log"),
            desc: ExternDesc::Func(function_type),
        });
        comp.push_core_module(WasmModule::default().encode());
        let bytes = comp.encode();

        let exact_ok = ComponentValidationContract {
            expect_memory64: false,
            expected_core_imports: Vec::new(),
            allowed_component_imports: vec![std::sync::Arc::from("log")],
            require_exact_component_imports: true,
        };
        validate_wasm_component_binary(&bytes, &exact_ok)
            .expect("exact admitted component import must pass");

        let ambient_rejected = ComponentValidationContract {
            expect_memory64: false,
            expected_core_imports: Vec::new(),
            allowed_component_imports: Vec::new(),
            require_exact_component_imports: true,
        };
        let error = validate_wasm_component_binary(&bytes, &ambient_rejected)
            .expect_err("un-admitted component import must fail");
        assert!(error.message.contains("zero-ambient-import contract"));

        let missing_rejected = ComponentValidationContract {
            expect_memory64: false,
            expected_core_imports: Vec::new(),
            allowed_component_imports: vec![
                std::sync::Arc::from("log"),
                std::sync::Arc::from("clock"),
            ],
            require_exact_component_imports: true,
        };
        let err2 = validate_wasm_component_binary(&bytes, &missing_rejected)
            .expect_err("missing required component import must fail");
        assert!(
            err2.message
                .contains("missing from ComponentImport section")
        );

        // Component without any CoreModule section must fail.
        let empty_comp = ComponentBuilder::new().encode();
        let err3 =
            validate_wasm_component_binary(&empty_comp, &ComponentValidationContract::default())
                .expect_err("component without CoreModule must fail");
        assert!(err3.message.contains("no CoreModule section"));
    }
}
