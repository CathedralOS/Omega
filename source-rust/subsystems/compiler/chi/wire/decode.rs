//! Fail-closed `CHI\0` Version 1 binary decoder with pre-allocation checks,
//! UTF-8 validation, postorder acyclicity enforcement, and trailing-byte refusal.

use crate::error::{ChiWireError, ChiWireErrorKind};
use crate::limits::ChiDecodeLimits;
use crate::{CHI_WIRE_FLAGS, CHI_WIRE_MAGIC, CHI_WIRE_VERSION};
use chi::{
    ChiBinaryOp, ChiBorrowMode, ChiCallTarget, ChiCompareOp, ChiCrashCause, ChiExprId, ChiExprKind,
    ChiFieldInit, ChiImportedMachine, ChiImportedNominal, ChiLocalNominal, ChiMachine, ChiMatchArm,
    ChiModule, ChiMultiplicity, ChiNominalKind, ChiOrigin, ChiOverflowPolicy, ChiParameter,
    ChiPattern, ChiPropId, ChiPropKind, ChiRange, ChiRanking, ChiRecordField, ChiScalarType,
    ChiSecrecy, ChiSimdOp, ChiStmtId, ChiStmtKind, ChiStrId, ChiSumCase, ChiTermBinaryOp,
    ChiTermId, ChiTermKind, ChiType, ChiTypeId, ChiUnaryOp,
};

struct Cursor<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, offset: 0 }
    }

    #[inline]
    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.offset)
    }

    fn read_bytes(&mut self, len: usize) -> Result<&'a [u8], ChiWireError> {
        let end = self
            .offset
            .checked_add(len)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnexpectedEof, self.offset))?;
        if end > self.bytes.len() {
            return Err(ChiWireError::new(
                ChiWireErrorKind::UnexpectedEof,
                self.offset,
            ));
        }
        let slice = &self.bytes[self.offset..end];
        self.offset = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, ChiWireError> {
        let slice = self.read_bytes(1)?;
        Ok(slice[0])
    }

    fn read_bool(&mut self) -> Result<bool, ChiWireError> {
        let pos = self.offset;
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(ChiWireError::new(ChiWireErrorKind::InvalidBoolTag, pos)),
        }
    }

    fn read_u16(&mut self) -> Result<u16, ChiWireError> {
        let slice = self.read_bytes(2)?;
        Ok(u16::from_le_bytes([slice[0], slice[1]]))
    }

    fn read_u32(&mut self) -> Result<u32, ChiWireError> {
        let slice = self.read_bytes(4)?;
        Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
    }

    fn read_u64(&mut self) -> Result<u64, ChiWireError> {
        let slice = self.read_bytes(8)?;
        Ok(u64::from_le_bytes([
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ]))
    }

    fn read_i128(&mut self) -> Result<i128, ChiWireError> {
        let slice = self.read_bytes(16)?;
        let mut buf = [0u8; 16];
        buf.copy_from_slice(slice);
        Ok(i128::from_le_bytes(buf))
    }

    fn read_count(&mut self, max_count: u32, min_entry_bytes: usize) -> Result<u32, ChiWireError> {
        let pos = self.offset;
        let count = self.read_u32()?;
        if count > max_count {
            return Err(ChiWireError::new(ChiWireErrorKind::LimitExceeded, pos));
        }
        let min_bytes = (count as usize)
            .checked_mul(min_entry_bytes)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::CountOverflow, pos))?;
        if min_bytes > self.remaining() {
            return Err(ChiWireError::new(ChiWireErrorKind::UnexpectedEof, pos));
        }
        Ok(count)
    }

    fn read_str_id(&mut self, string_count: u32) -> Result<ChiStrId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw > string_count {
            return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, pos));
        }
        Ok(ChiStrId(raw))
    }

    fn read_type_id(&mut self, type_count: u32) -> Result<ChiTypeId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 || raw > type_count {
            return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, pos));
        }
        Ok(ChiTypeId(raw))
    }

    fn read_opt_type_id(&mut self, type_count: u32) -> Result<Option<ChiTypeId>, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 {
            return Ok(None);
        }
        if raw > type_count {
            return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, pos));
        }
        Ok(Some(ChiTypeId(raw)))
    }

    fn read_postorder_term_id(&mut self, current_id: u32) -> Result<ChiTermId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 || raw >= current_id {
            return Err(ChiWireError::new(ChiWireErrorKind::PostorderViolation, pos));
        }
        Ok(ChiTermId(raw))
    }

    fn read_term_id(&mut self, term_count: u32) -> Result<ChiTermId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 || raw > term_count {
            return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, pos));
        }
        Ok(ChiTermId(raw))
    }

    fn read_postorder_prop_id(&mut self, current_id: u32) -> Result<ChiPropId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 || raw >= current_id {
            return Err(ChiWireError::new(ChiWireErrorKind::PostorderViolation, pos));
        }
        Ok(ChiPropId(raw))
    }

    fn read_prop_id(&mut self, prop_count: u32) -> Result<ChiPropId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 || raw > prop_count {
            return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, pos));
        }
        Ok(ChiPropId(raw))
    }

    fn read_postorder_expr_id(&mut self, current_id: u32) -> Result<ChiExprId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 || raw >= current_id {
            return Err(ChiWireError::new(ChiWireErrorKind::PostorderViolation, pos));
        }
        Ok(ChiExprId(raw))
    }

    fn read_expr_id(&mut self, expr_count: u32) -> Result<ChiExprId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 || raw > expr_count {
            return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, pos));
        }
        Ok(ChiExprId(raw))
    }

    fn read_opt_expr_id(&mut self, expr_count: u32) -> Result<Option<ChiExprId>, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 {
            return Ok(None);
        }
        if raw > expr_count {
            return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, pos));
        }
        Ok(Some(ChiExprId(raw)))
    }

    fn read_postorder_stmt_id(&mut self, current_id: u32) -> Result<ChiStmtId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 || raw >= current_id {
            return Err(ChiWireError::new(ChiWireErrorKind::PostorderViolation, pos));
        }
        Ok(ChiStmtId(raw))
    }

    fn read_stmt_id(&mut self, stmt_count: u32) -> Result<ChiStmtId, ChiWireError> {
        let pos = self.offset;
        let raw = self.read_u32()?;
        if raw == 0 || raw > stmt_count {
            return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, pos));
        }
        Ok(ChiStmtId(raw))
    }

    fn read_origin(&mut self, string_count: u32) -> Result<ChiOrigin, ChiWireError> {
        let pos = self.offset;
        match self.read_u8()? {
            0 => Ok(ChiOrigin::None),
            1 => {
                let file_id = self.read_u32()?;
                let start_byte = self.read_u32()?;
                let byte_len = self.read_u32()?;
                Ok(ChiOrigin::SourceSpan {
                    file_id,
                    start_byte,
                    byte_len,
                })
            }
            2 => {
                let guest_pc = self.read_u64()?;
                let op_index = self.read_u32()?;
                let tag = self.read_str_id(string_count)?;
                Ok(ChiOrigin::GeneratorLocation {
                    guest_pc,
                    op_index,
                    tag,
                })
            }
            _ => Err(ChiWireError::new(ChiWireErrorKind::UnknownTag, pos)),
        }
    }

    fn read_call_target(&mut self) -> Result<ChiCallTarget, ChiWireError> {
        let pos = self.offset;
        let tag = self.read_u8()?;
        let index = self.read_u32()?;
        match tag {
            1 => Ok(ChiCallTarget::LocalMachine(index)),
            2 => Ok(ChiCallTarget::ImportedMachine(index)),
            3 => Ok(ChiCallTarget::NestedMachine(index)),
            _ => Err(ChiWireError::new(ChiWireErrorKind::UnknownTag, pos)),
        }
    }
}

pub(crate) fn decode_module(
    bytes: &[u8],
    limits: &ChiDecodeLimits,
) -> Result<ChiModule, ChiWireError> {
    if bytes.len() > limits.max_input_bytes {
        return Err(ChiWireError::new(ChiWireErrorKind::InputTooLarge, 0));
    }

    let mut cursor = Cursor::new(bytes);

    // Header
    let magic = cursor.read_bytes(4)?;
    if magic != CHI_WIRE_MAGIC {
        return Err(ChiWireError::new(ChiWireErrorKind::InvalidMagic, 0));
    }
    let version_offset = cursor.offset;
    let version = cursor.read_u32()?;
    if version != CHI_WIRE_VERSION {
        return Err(ChiWireError::new(
            ChiWireErrorKind::UnsupportedVersion,
            version_offset,
        ));
    }
    let flags_offset = cursor.offset;
    let flags = cursor.read_u32()?;
    if flags != CHI_WIRE_FLAGS {
        return Err(ChiWireError::new(
            ChiWireErrorKind::NonZeroReservedFlags,
            flags_offset,
        ));
    }

    let mut module = ChiModule::new();

    // Table 1: string_pool
    let string_count = cursor.read_count(limits.max_strings, 4)?;
    let mut total_string_bytes = 0usize;
    for _ in 0..string_count {
        let len_offset = cursor.offset;
        let byte_len = cursor.read_u32()?;
        if byte_len > limits.max_string_bytes {
            return Err(ChiWireError::new(
                ChiWireErrorKind::LimitExceeded,
                len_offset,
            ));
        }
        total_string_bytes = total_string_bytes
            .checked_add(byte_len as usize)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::CountOverflow, len_offset))?;
        if total_string_bytes > limits.max_total_string_bytes {
            return Err(ChiWireError::new(
                ChiWireErrorKind::LimitExceeded,
                len_offset,
            ));
        }
        let text_offset = cursor.offset;
        let raw_bytes = cursor.read_bytes(byte_len as usize)?;
        let text = std::str::from_utf8(raw_bytes)
            .map_err(|_| ChiWireError::new(ChiWireErrorKind::InvalidUtf8, text_offset))?;
        module
            .strings
            .push_raw(text)
            .map_err(|_| ChiWireError::new(ChiWireErrorKind::CountOverflow, text_offset))?;
    }

    // Table 2: types
    let type_count = cursor.read_count(limits.max_types, 1)?;
    module.types.reserve(type_count as usize);
    for _ in 0..type_count {
        let tag_pos = cursor.offset;
        let tag = cursor.read_u8()?;
        let chi_type = match tag {
            1 => ChiType::Unit,
            2 => {
                let scalar_pos = cursor.offset;
                let scalar = ChiScalarType::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, scalar_pos))?;
                let sec_pos = cursor.offset;
                let secrecy = ChiSecrecy::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, sec_pos))?;
                let pol_pos = cursor.offset;
                let policy = ChiOverflowPolicy::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, pol_pos))?;
                ChiType::Scalar {
                    scalar,
                    secrecy,
                    policy,
                }
            }
            3 => {
                let element = cursor.read_type_id(type_count)?;
                let length = cursor.read_u64()?;
                ChiType::FixedArray { element, length }
            }
            4 => ChiType::SharedSlice {
                element: cursor.read_type_id(type_count)?,
            },
            5 => ChiType::MutableSlice {
                element: cursor.read_type_id(type_count)?,
            },
            6 => ChiType::SharedRef {
                target: cursor.read_type_id(type_count)?,
            },
            7 => ChiType::MutableRef {
                target: cursor.read_type_id(type_count)?,
            },
            8 => ChiType::LocalNominal {
                decl_index: cursor.read_u32()?,
            },
            9 => ChiType::ImportedNominal {
                import_index: cursor.read_u32()?,
            },
            10 => {
                let elem_pos = cursor.offset;
                let element = ChiScalarType::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, elem_pos))?;
                let lanes = cursor.read_u16()?;
                let sec_pos = cursor.offset;
                let secrecy = ChiSecrecy::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, sec_pos))?;
                ChiType::PackedVector {
                    element,
                    lanes,
                    secrecy,
                }
            }
            _ => return Err(ChiWireError::new(ChiWireErrorKind::UnknownTag, tag_pos)),
        };
        module.types.push(chi_type);
    }

    // Table 3: local_nominals
    let local_nominal_count = cursor.read_count(limits.max_local_nominals, 11)?;
    module.local_nominals.reserve(local_nominal_count as usize);
    for _ in 0..local_nominal_count {
        let name = cursor.read_str_id(string_count)?;
        let kind_pos = cursor.offset;
        let kind = ChiNominalKind::from_wire_tag(cursor.read_u8()?)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, kind_pos))?;
        let mult_pos = cursor.offset;
        let multiplicity = ChiMultiplicity::from_wire_tag(cursor.read_u8()?)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, mult_pos))?;
        let origin = cursor.read_origin(string_count)?;
        let (fields, cases) = match kind {
            ChiNominalKind::Record => {
                let field_count = cursor.read_count(limits.max_list_items, 8)?;
                let start = checked_len_u32(module.record_fields.len(), cursor.offset)?;
                module.record_fields.reserve(field_count as usize);
                for _ in 0..field_count {
                    let field_name = cursor.read_str_id(string_count)?;
                    let field_type = cursor.read_type_id(type_count)?;
                    module.record_fields.push(ChiRecordField {
                        name: field_name,
                        field_type,
                    });
                }
                (ChiRange::new(start, field_count), ChiRange::EMPTY)
            }
            ChiNominalKind::Sum => {
                let case_count = cursor.read_count(limits.max_list_items, 8)?;
                let start = checked_len_u32(module.sum_cases.len(), cursor.offset)?;
                module.sum_cases.reserve(case_count as usize);
                for _ in 0..case_count {
                    let case_name = cursor.read_str_id(string_count)?;
                    let payload_type = cursor.read_opt_type_id(type_count)?;
                    module.sum_cases.push(ChiSumCase {
                        name: case_name,
                        payload_type,
                    });
                }
                (ChiRange::EMPTY, ChiRange::new(start, case_count))
            }
        };
        module.local_nominals.push(ChiLocalNominal {
            name,
            kind,
            multiplicity,
            fields,
            cases,
            origin,
        });
    }

    // Table 4: imported_nominals
    let imported_nominal_count = cursor.read_count(limits.max_imported_nominals, 17)?;
    module
        .imported_nominals
        .reserve(imported_nominal_count as usize);
    for _ in 0..imported_nominal_count {
        let package_name = cursor.read_str_id(string_count)?;
        let module_path = cursor.read_str_id(string_count)?;
        let declaration_name = cursor.read_str_id(string_count)?;
        let arg_count = cursor.read_count(limits.max_list_items, 4)?;
        let start = checked_len_u32(module.type_arg_ids.len(), cursor.offset)?;
        module.type_arg_ids.reserve(arg_count as usize);
        for _ in 0..arg_count {
            module.type_arg_ids.push(cursor.read_type_id(type_count)?);
        }
        let origin = cursor.read_origin(string_count)?;
        module.imported_nominals.push(ChiImportedNominal {
            package_name,
            module_path,
            declaration_name,
            type_args: ChiRange::new(start, arg_count),
            origin,
        });
    }

    // Table 5: imported_machines
    let imported_machine_count = cursor.read_count(limits.max_imported_machines, 26)?;
    module
        .imported_machines
        .reserve(imported_machine_count as usize);
    for _ in 0..imported_machine_count {
        let package_name = cursor.read_str_id(string_count)?;
        let module_path = cursor.read_str_id(string_count)?;
        let declaration_name = cursor.read_str_id(string_count)?;
        let is_requirement_slot = cursor.read_bool()?;
        let param_count = cursor.read_count(limits.max_list_items, 9)?;
        let param_start = checked_len_u32(module.parameters.len(), cursor.offset)?;
        module.parameters.reserve(param_count as usize);
        for _ in 0..param_count {
            let param_name = cursor.read_str_id(string_count)?;
            let param_type = cursor.read_type_id(type_count)?;
            let mode_pos = cursor.offset;
            let borrow_mode = ChiBorrowMode::from_wire_tag(cursor.read_u8()?)
                .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, mode_pos))?;
            module.parameters.push(ChiParameter {
                name: param_name,
                param_type,
                borrow_mode,
            });
        }
        let return_type = cursor.read_type_id(type_count)?;
        let reach_count = cursor.read_count(limits.max_list_items, 4)?;
        let reach_start = checked_len_u32(module.reach_names.len(), cursor.offset)?;
        module.reach_names.reserve(reach_count as usize);
        for _ in 0..reach_count {
            module.reach_names.push(cursor.read_str_id(string_count)?);
        }
        let origin = cursor.read_origin(string_count)?;
        module.imported_machines.push(ChiImportedMachine {
            package_name,
            module_path,
            declaration_name,
            is_requirement_slot,
            parameters: ChiRange::new(param_start, param_count),
            return_type,
            declared_reaches: ChiRange::new(reach_start, reach_count),
            origin,
        });
    }

    // Table 6: terms (strictly postorder)
    let term_count = cursor.read_count(limits.max_terms, 2)?;
    module.terms.reserve(term_count as usize);
    module.term_origins.reserve(term_count as usize);
    for slot in 0..term_count {
        let current_id = slot + 1;
        let tag_pos = cursor.offset;
        let kind = match cursor.read_u8()? {
            1 => ChiTermKind::IntConst(cursor.read_i128()?),
            2 => ChiTermKind::Param(cursor.read_u32()?),
            3 => ChiTermKind::Result,
            4 => ChiTermKind::SliceLength(cursor.read_postorder_term_id(current_id)?),
            5 => {
                let base = cursor.read_postorder_term_id(current_id)?;
                let field_name = cursor.read_str_id(string_count)?;
                ChiTermKind::Field { base, field_name }
            }
            6 => {
                let op_pos = cursor.offset;
                let op = ChiTermBinaryOp::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, op_pos))?;
                let left = cursor.read_postorder_term_id(current_id)?;
                let right = cursor.read_postorder_term_id(current_id)?;
                ChiTermKind::Binary { op, left, right }
            }
            7 => ChiTermKind::Old(cursor.read_postorder_term_id(current_id)?),
            _ => return Err(ChiWireError::new(ChiWireErrorKind::UnknownTag, tag_pos)),
        };
        let origin = cursor.read_origin(string_count)?;
        module.terms.push(kind);
        module.term_origins.push(origin);
    }

    // Table 7: props (strictly postorder)
    let prop_count = cursor.read_count(limits.max_props, 3)?;
    module.props.reserve(prop_count as usize);
    module.prop_origins.reserve(prop_count as usize);
    for slot in 0..prop_count {
        let current_id = slot + 1;
        let tag_pos = cursor.offset;
        let kind = match cursor.read_u8()? {
            1 => ChiPropKind::BoolConst(cursor.read_bool()?),
            2 => {
                let op_pos = cursor.offset;
                let op = ChiCompareOp::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, op_pos))?;
                let left = cursor.read_term_id(term_count)?;
                let right = cursor.read_term_id(term_count)?;
                ChiPropKind::Compare { op, left, right }
            }
            3 => ChiPropKind::And {
                left: cursor.read_postorder_prop_id(current_id)?,
                right: cursor.read_postorder_prop_id(current_id)?,
            },
            4 => ChiPropKind::Or {
                left: cursor.read_postorder_prop_id(current_id)?,
                right: cursor.read_postorder_prop_id(current_id)?,
            },
            5 => ChiPropKind::Not(cursor.read_postorder_prop_id(current_id)?),
            6 => ChiPropKind::Implies {
                premise: cursor.read_postorder_prop_id(current_id)?,
                conclusion: cursor.read_postorder_prop_id(current_id)?,
            },
            _ => return Err(ChiWireError::new(ChiWireErrorKind::UnknownTag, tag_pos)),
        };
        let origin = cursor.read_origin(string_count)?;
        module.props.push(kind);
        module.prop_origins.push(origin);
    }

    // Table 8: exprs (strictly postorder)
    let expr_count = cursor.read_count(limits.max_exprs, 3)?;
    module.exprs.reserve(expr_count as usize);
    module.expr_origins.reserve(expr_count as usize);
    for slot in 0..expr_count {
        let current_id = slot + 1;
        let tag_pos = cursor.offset;
        let kind = match cursor.read_u8()? {
            1 => ChiExprKind::ConstBool(cursor.read_bool()?),
            2 => {
                let value = cursor.read_i128()?;
                let sc_pos = cursor.offset;
                let scalar = ChiScalarType::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, sc_pos))?;
                let sec_pos = cursor.offset;
                let secrecy = ChiSecrecy::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, sec_pos))?;
                let pol_pos = cursor.offset;
                let policy = ChiOverflowPolicy::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, pol_pos))?;
                ChiExprKind::ConstInt {
                    value,
                    scalar,
                    secrecy,
                    policy,
                }
            }
            3 => {
                let bits = cursor.read_u64()?;
                let sc_pos = cursor.offset;
                let scalar = ChiScalarType::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, sc_pos))?;
                ChiExprKind::ConstFloat { bits, scalar }
            }
            4 => ChiExprKind::Param(cursor.read_u32()?),
            5 => ChiExprKind::Local(cursor.read_u32()?),
            6 => {
                let op_pos = cursor.offset;
                let op = ChiBinaryOp::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, op_pos))?;
                let left = cursor.read_postorder_expr_id(current_id)?;
                let right = cursor.read_postorder_expr_id(current_id)?;
                ChiExprKind::Binary { op, left, right }
            }
            7 => {
                let op_pos = cursor.offset;
                let op = ChiUnaryOp::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, op_pos))?;
                let operand = cursor.read_postorder_expr_id(current_id)?;
                ChiExprKind::Unary { op, operand }
            }
            8 => {
                let operand = cursor.read_postorder_expr_id(current_id)?;
                let target = cursor.read_type_id(type_count)?;
                ChiExprKind::Cast { operand, target }
            }
            9 => ChiExprKind::Classify {
                operand: cursor.read_postorder_expr_id(current_id)?,
            },
            10 => {
                let operand = cursor.read_postorder_expr_id(current_id)?;
                let service_import = cursor.read_u32()?;
                ChiExprKind::Declassify {
                    operand,
                    service_import,
                }
            }
            11 => ChiExprKind::Select {
                condition: cursor.read_postorder_expr_id(current_id)?,
                when_true: cursor.read_postorder_expr_id(current_id)?,
                when_false: cursor.read_postorder_expr_id(current_id)?,
            },
            12 => ChiExprKind::SliceLength {
                slice: cursor.read_postorder_expr_id(current_id)?,
            },
            13 => ChiExprKind::IndexLoad {
                base: cursor.read_postorder_expr_id(current_id)?,
                index: cursor.read_postorder_expr_id(current_id)?,
            },
            14 => ChiExprKind::Subslice {
                base: cursor.read_postorder_expr_id(current_id)?,
                start: cursor.read_postorder_expr_id(current_id)?,
                end: cursor.read_postorder_expr_id(current_id)?,
                mutable: cursor.read_bool()?,
            },
            15 => ChiExprKind::FieldRead {
                base: cursor.read_postorder_expr_id(current_id)?,
                field_name: cursor.read_str_id(string_count)?,
            },
            16 => ChiExprKind::BorrowPlace {
                base: cursor.read_postorder_expr_id(current_id)?,
                mutable: cursor.read_bool()?,
            },
            17 => {
                let nominal_type = cursor.read_type_id(type_count)?;
                let field_count = cursor.read_count(limits.max_list_items, 8)?;
                let start = checked_len_u32(module.field_inits.len(), cursor.offset)?;
                module.field_inits.reserve(field_count as usize);
                for _ in 0..field_count {
                    let field_name = cursor.read_str_id(string_count)?;
                    let value = cursor.read_postorder_expr_id(current_id)?;
                    module.field_inits.push(ChiFieldInit { field_name, value });
                }
                ChiExprKind::RecordLiteral {
                    nominal_type,
                    fields: ChiRange::new(start, field_count),
                }
            }
            18 => {
                let nominal_type = cursor.read_type_id(type_count)?;
                let case_name = cursor.read_str_id(string_count)?;
                let payload_pos = cursor.offset;
                let payload_raw = cursor.read_u32()?;
                let payload = if payload_raw == 0 {
                    None
                } else if payload_raw >= current_id {
                    return Err(ChiWireError::new(
                        ChiWireErrorKind::PostorderViolation,
                        payload_pos,
                    ));
                } else {
                    Some(ChiExprId(payload_raw))
                };
                ChiExprKind::SumLiteral {
                    nominal_type,
                    case_name,
                    payload,
                }
            }
            19 => {
                let element_type = cursor.read_type_id(type_count)?;
                let elem_count = cursor.read_count(limits.max_list_items, 4)?;
                let start = checked_len_u32(module.expr_args.len(), cursor.offset)?;
                module.expr_args.reserve(elem_count as usize);
                for _ in 0..elem_count {
                    module
                        .expr_args
                        .push(cursor.read_postorder_expr_id(current_id)?);
                }
                ChiExprKind::ArrayLiteral {
                    element_type,
                    elements: ChiRange::new(start, elem_count),
                }
            }
            20 => {
                let target = cursor.read_call_target()?;
                let arg_count = cursor.read_count(limits.max_list_items, 4)?;
                let start = checked_len_u32(module.expr_args.len(), cursor.offset)?;
                module.expr_args.reserve(arg_count as usize);
                for _ in 0..arg_count {
                    module
                        .expr_args
                        .push(cursor.read_postorder_expr_id(current_id)?);
                }
                ChiExprKind::Call {
                    target,
                    args: ChiRange::new(start, arg_count),
                }
            }
            21 => {
                let op_pos = cursor.offset;
                let op = ChiSimdOp::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, op_pos))?;
                let lane_mask = cursor.read_u32()?;
                let arg_count = cursor.read_count(limits.max_list_items, 4)?;
                let start = checked_len_u32(module.expr_args.len(), cursor.offset)?;
                module.expr_args.reserve(arg_count as usize);
                for _ in 0..arg_count {
                    module
                        .expr_args
                        .push(cursor.read_postorder_expr_id(current_id)?);
                }
                ChiExprKind::SimdOp {
                    op,
                    args: ChiRange::new(start, arg_count),
                    lane_mask,
                }
            }
            22 => ChiExprKind::Move(cursor.read_postorder_expr_id(current_id)?),
            _ => return Err(ChiWireError::new(ChiWireErrorKind::UnknownTag, tag_pos)),
        };
        let origin = cursor.read_origin(string_count)?;
        module.exprs.push(kind);
        module.expr_origins.push(origin);
    }

    // Table 9: stmts (strictly postorder)
    let stmt_count = cursor.read_count(limits.max_stmts, 3)?;
    module.stmts.reserve(stmt_count as usize);
    module.stmt_origins.reserve(stmt_count as usize);
    for slot in 0..stmt_count {
        let current_id = slot + 1;
        let tag_pos = cursor.offset;
        let kind = match cursor.read_u8()? {
            1 => ChiStmtKind::Let {
                local_index: cursor.read_u32()?,
                name: cursor.read_str_id(string_count)?,
                value_type: cursor.read_type_id(type_count)?,
                mutable: cursor.read_bool()?,
                init: cursor.read_expr_id(expr_count)?,
            },
            2 => ChiStmtKind::AssignLocal {
                local_index: cursor.read_u32()?,
                value: cursor.read_expr_id(expr_count)?,
            },
            3 => ChiStmtKind::AssignField {
                base: cursor.read_expr_id(expr_count)?,
                field_name: cursor.read_str_id(string_count)?,
                value: cursor.read_expr_id(expr_count)?,
            },
            4 => ChiStmtKind::IndexStore {
                base: cursor.read_expr_id(expr_count)?,
                index: cursor.read_expr_id(expr_count)?,
                value: cursor.read_expr_id(expr_count)?,
            },
            5 => ChiStmtKind::ExprStmt {
                expr: cursor.read_expr_id(expr_count)?,
            },
            6 => {
                let scrutinee = cursor.read_expr_id(expr_count)?;
                let arm_count = cursor.read_count(limits.max_list_items, 10)?;
                let arm_start = checked_len_u32(module.match_arms.len(), cursor.offset)?;
                module.match_arms.reserve(arm_count as usize);
                for _ in 0..arm_count {
                    let pat_pos = cursor.offset;
                    let pattern = match cursor.read_u8()? {
                        1 => ChiPattern::Wildcard,
                        2 => ChiPattern::BoolLiteral(cursor.read_bool()?),
                        3 => ChiPattern::IntLiteral(cursor.read_i128()?),
                        4 => {
                            let case_name = cursor.read_str_id(string_count)?;
                            let has_binding = cursor.read_bool()?;
                            let binding_local = if has_binding {
                                Some(cursor.read_u32()?)
                            } else {
                                None
                            };
                            ChiPattern::SumCase {
                                case_name,
                                binding_local,
                            }
                        }
                        _ => return Err(ChiWireError::new(ChiWireErrorKind::UnknownTag, pat_pos)),
                    };
                    let body_count = cursor.read_count(limits.max_list_items, 4)?;
                    let body_start = checked_len_u32(module.stmt_lists.len(), cursor.offset)?;
                    module.stmt_lists.reserve(body_count as usize);
                    for _ in 0..body_count {
                        module
                            .stmt_lists
                            .push(cursor.read_postorder_stmt_id(current_id)?);
                    }
                    let result_expr = cursor.read_opt_expr_id(expr_count)?;
                    let arm_origin = cursor.read_origin(string_count)?;
                    module.match_arms.push(ChiMatchArm {
                        pattern,
                        body_stmts: ChiRange::new(body_start, body_count),
                        result_expr,
                        origin: arm_origin,
                    });
                }
                ChiStmtKind::LocalMatch {
                    scrutinee,
                    arms: ChiRange::new(arm_start, arm_count),
                }
            }
            7 => ChiStmtKind::Return {
                value: cursor.read_opt_expr_id(expr_count)?,
            },
            8 => {
                let target = cursor.read_call_target()?;
                let arg_count = cursor.read_count(limits.max_list_items, 4)?;
                let start = checked_len_u32(module.expr_args.len(), cursor.offset)?;
                module.expr_args.reserve(arg_count as usize);
                for _ in 0..arg_count {
                    module.expr_args.push(cursor.read_expr_id(expr_count)?);
                }
                ChiStmtKind::Transition {
                    target,
                    args: ChiRange::new(start, arg_count),
                }
            }
            9 => {
                let cause_pos = cursor.offset;
                let cause = ChiCrashCause::from_wire_tag(cursor.read_u8()?)
                    .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, cause_pos))?;
                ChiStmtKind::Crash { cause }
            }
            _ => return Err(ChiWireError::new(ChiWireErrorKind::UnknownTag, tag_pos)),
        };
        let origin = cursor.read_origin(string_count)?;
        module.stmts.push(kind);
        module.stmt_origins.push(origin);
    }

    // Table 10: machines + entry_machine
    let machine_count = cursor.read_count(limits.max_machines, 43)?;
    let entry_pos = cursor.offset;
    let entry_raw = cursor.read_u32()?;
    module.entry_machine = if entry_raw == 0 {
        None
    } else if entry_raw > machine_count {
        return Err(ChiWireError::new(
            ChiWireErrorKind::InvalidReference,
            entry_pos,
        ));
    } else {
        Some(entry_raw - 1)
    };
    module.machines.reserve(machine_count as usize);
    for _ in 0..machine_count {
        let name = cursor.read_str_id(string_count)?;
        let is_public = cursor.read_bool()?;
        let parent_pos = cursor.offset;
        let parent_raw = cursor.read_u32()?;
        let parent_machine = if parent_raw == 0 {
            None
        } else if parent_raw > machine_count {
            return Err(ChiWireError::new(
                ChiWireErrorKind::InvalidReference,
                parent_pos,
            ));
        } else {
            Some(parent_raw - 1)
        };
        let param_count = cursor.read_count(limits.max_list_items, 9)?;
        let param_start = checked_len_u32(module.parameters.len(), cursor.offset)?;
        module.parameters.reserve(param_count as usize);
        for _ in 0..param_count {
            let param_name = cursor.read_str_id(string_count)?;
            let param_type = cursor.read_type_id(type_count)?;
            let mode_pos = cursor.offset;
            let borrow_mode = ChiBorrowMode::from_wire_tag(cursor.read_u8()?)
                .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, mode_pos))?;
            module.parameters.push(ChiParameter {
                name: param_name,
                param_type,
                borrow_mode,
            });
        }
        let return_type = cursor.read_type_id(type_count)?;

        let req_count = cursor.read_count(limits.max_list_items, 4)?;
        let req_start = checked_len_u32(module.prop_lists.len(), cursor.offset)?;
        module.prop_lists.reserve(req_count as usize);
        for _ in 0..req_count {
            module.prop_lists.push(cursor.read_prop_id(prop_count)?);
        }

        let ens_count = cursor.read_count(limits.max_list_items, 4)?;
        let ens_start = checked_len_u32(module.prop_lists.len(), cursor.offset)?;
        module.prop_lists.reserve(ens_count as usize);
        for _ in 0..ens_count {
            module.prop_lists.push(cursor.read_prop_id(prop_count)?);
        }

        let reach_count = cursor.read_count(limits.max_list_items, 4)?;
        let reach_start = checked_len_u32(module.reach_names.len(), cursor.offset)?;
        module.reach_names.reserve(reach_count as usize);
        for _ in 0..reach_count {
            module.reach_names.push(cursor.read_str_id(string_count)?);
        }

        let crash_count = cursor.read_count(limits.max_list_items, 1)?;
        let crash_start = checked_len_u32(module.crash_causes.len(), cursor.offset)?;
        module.crash_causes.reserve(crash_count as usize);
        for _ in 0..crash_count {
            let cause_pos = cursor.offset;
            let cause = ChiCrashCause::from_wire_tag(cursor.read_u8()?)
                .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::UnknownTag, cause_pos))?;
            module.crash_causes.push(cause);
        }

        let rank_pos = cursor.offset;
        let ranking = match cursor.read_u8()? {
            0 => ChiRanking::None,
            1 => ChiRanking::Term(cursor.read_term_id(term_count)?),
            2 => {
                let rank_count = cursor.read_count(limits.max_list_items, 4)?;
                let rank_start = checked_len_u32(module.term_lists.len(), cursor.offset)?;
                module.term_lists.reserve(rank_count as usize);
                for _ in 0..rank_count {
                    module.term_lists.push(cursor.read_term_id(term_count)?);
                }
                ChiRanking::Lexicographic(ChiRange::new(rank_start, rank_count))
            }
            _ => return Err(ChiWireError::new(ChiWireErrorKind::UnknownTag, rank_pos)),
        };

        let body_count = cursor.read_count(limits.max_list_items, 4)?;
        let body_start = checked_len_u32(module.stmt_lists.len(), cursor.offset)?;
        module.stmt_lists.reserve(body_count as usize);
        for _ in 0..body_count {
            module.stmt_lists.push(cursor.read_stmt_id(stmt_count)?);
        }

        let origin = cursor.read_origin(string_count)?;
        module.machines.push(ChiMachine {
            name,
            is_public,
            parent_machine,
            parameters: ChiRange::new(param_start, param_count),
            return_type,
            requires: ChiRange::new(req_start, req_count),
            ensures: ChiRange::new(ens_start, ens_count),
            reaches: ChiRange::new(reach_start, reach_count),
            crashes: ChiRange::new(crash_start, crash_count),
            ranking,
            body_stmts: ChiRange::new(body_start, body_count),
            origin,
        });
    }

    // Reject trailing bytes!
    if cursor.offset != bytes.len() {
        return Err(ChiWireError::new(
            ChiWireErrorKind::TrailingBytes,
            cursor.offset,
        ));
    }

    Ok(module)
}

#[inline]
fn checked_len_u32(len: usize, offset: usize) -> Result<u32, ChiWireError> {
    u32::try_from(len).map_err(|_| ChiWireError::new(ChiWireErrorKind::CountOverflow, offset))
}
