//! Deterministic `CHI\0` Version 1 binary encoder.

use crate::error::{ChiWireError, ChiWireErrorKind};
use crate::{CHI_WIRE_FLAGS, CHI_WIRE_MAGIC, CHI_WIRE_VERSION};
use chi::{
    ChiCallTarget, ChiExprId, ChiExprKind, ChiModuleView, ChiNominalKind, ChiOrigin, ChiPattern,
    ChiPropId, ChiPropKind, ChiRanking, ChiStmtId, ChiStmtKind, ChiStrId, ChiTermId, ChiTermKind,
    ChiType, ChiTypeId,
};

pub(crate) fn encode_module(view: ChiModuleView<'_>) -> Result<Vec<u8>, ChiWireError> {
    if !view.strings.validate() {
        return Err(ChiWireError::new(ChiWireErrorKind::MalformedInputModule, 0));
    }
    if view.term_origins.len() != view.terms.len()
        || view.prop_origins.len() != view.props.len()
        || view.expr_origins.len() != view.exprs.len()
        || view.stmt_origins.len() != view.stmts.len()
    {
        return Err(ChiWireError::new(ChiWireErrorKind::MalformedInputModule, 0));
    }

    let mut out = Vec::with_capacity(256);
    // Header
    out.extend_from_slice(&CHI_WIRE_MAGIC);
    write_u32(&mut out, CHI_WIRE_VERSION);
    write_u32(&mut out, CHI_WIRE_FLAGS);

    let string_count = to_u32(view.strings.len())?;
    let type_count = to_u32(view.types.len())?;
    let term_count = to_u32(view.terms.len())?;
    let prop_count = to_u32(view.props.len())?;
    let expr_count = to_u32(view.exprs.len())?;
    let stmt_count = to_u32(view.stmts.len())?;
    let machine_count = to_u32(view.machines.len())?;

    // Table 1: string_pool
    write_u32(&mut out, string_count);
    for entry_index in 0..view.strings.len() {
        let id = ChiStrId((entry_index + 1) as u32);
        let text = view.strings.get(id).ok_or_else(|| {
            ChiWireError::new(ChiWireErrorKind::MalformedInputModule, entry_index)
        })?;
        let byte_len = to_u32(text.len())?;
        write_u32(&mut out, byte_len);
        out.extend_from_slice(text.as_bytes());
    }

    // Table 2: types
    write_u32(&mut out, type_count);
    for (slot, &chi_type) in view.types.iter().enumerate() {
        match chi_type {
            ChiType::Unit => {
                out.push(1);
            }
            ChiType::Scalar {
                scalar,
                secrecy,
                policy,
            } => {
                out.push(2);
                out.push(scalar.wire_tag());
                out.push(secrecy.wire_tag());
                out.push(policy.wire_tag());
            }
            ChiType::FixedArray { element, length } => {
                check_type_ref(element, type_count, slot)?;
                out.push(3);
                write_u32(&mut out, element.raw());
                write_u64(&mut out, length);
            }
            ChiType::SharedSlice { element } => {
                check_type_ref(element, type_count, slot)?;
                out.push(4);
                write_u32(&mut out, element.raw());
            }
            ChiType::MutableSlice { element } => {
                check_type_ref(element, type_count, slot)?;
                out.push(5);
                write_u32(&mut out, element.raw());
            }
            ChiType::SharedRef { target } => {
                check_type_ref(target, type_count, slot)?;
                out.push(6);
                write_u32(&mut out, target.raw());
            }
            ChiType::MutableRef { target } => {
                check_type_ref(target, type_count, slot)?;
                out.push(7);
                write_u32(&mut out, target.raw());
            }
            ChiType::LocalNominal { decl_index } => {
                out.push(8);
                write_u32(&mut out, decl_index);
            }
            ChiType::ImportedNominal { import_index } => {
                out.push(9);
                write_u32(&mut out, import_index);
            }
            ChiType::PackedVector {
                element,
                lanes,
                secrecy,
            } => {
                out.push(10);
                out.push(element.wire_tag());
                write_u16(&mut out, lanes);
                out.push(secrecy.wire_tag());
            }
        }
    }

    // Table 3: local_nominals
    write_u32(&mut out, to_u32(view.local_nominals.len())?);
    for (slot, nominal) in view.local_nominals.iter().enumerate() {
        check_str_ref(nominal.name, string_count, slot)?;
        write_u32(&mut out, nominal.name.raw());
        out.push(nominal.kind.wire_tag());
        out.push(nominal.multiplicity.wire_tag());
        write_origin(&mut out, nominal.origin, string_count, slot)?;
        match nominal.kind {
            ChiNominalKind::Record => {
                let fields = nominal
                    .fields
                    .checked_slice(view.record_fields)
                    .ok_or_else(|| {
                        ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                    })?;
                write_u32(&mut out, to_u32(fields.len())?);
                for field in fields {
                    check_str_ref(field.name, string_count, slot)?;
                    check_type_ref(field.field_type, type_count, slot)?;
                    write_u32(&mut out, field.name.raw());
                    write_u32(&mut out, field.field_type.raw());
                }
            }
            ChiNominalKind::Sum => {
                let cases = nominal.cases.checked_slice(view.sum_cases).ok_or_else(|| {
                    ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                })?;
                write_u32(&mut out, to_u32(cases.len())?);
                for sum_case in cases {
                    check_str_ref(sum_case.name, string_count, slot)?;
                    write_u32(&mut out, sum_case.name.raw());
                    match sum_case.payload_type {
                        None => write_u32(&mut out, 0),
                        Some(ty_id) => {
                            check_type_ref(ty_id, type_count, slot)?;
                            write_u32(&mut out, ty_id.raw());
                        }
                    }
                }
            }
        }
    }

    // Table 4: imported_nominals
    write_u32(&mut out, to_u32(view.imported_nominals.len())?);
    for (slot, imported) in view.imported_nominals.iter().enumerate() {
        check_str_ref(imported.package_name, string_count, slot)?;
        check_str_ref(imported.module_path, string_count, slot)?;
        check_str_ref(imported.declaration_name, string_count, slot)?;
        write_u32(&mut out, imported.package_name.raw());
        write_u32(&mut out, imported.module_path.raw());
        write_u32(&mut out, imported.declaration_name.raw());
        let args = imported
            .type_args
            .checked_slice(view.type_arg_ids)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot))?;
        write_u32(&mut out, to_u32(args.len())?);
        for &arg_ty in args {
            check_type_ref(arg_ty, type_count, slot)?;
            write_u32(&mut out, arg_ty.raw());
        }
        write_origin(&mut out, imported.origin, string_count, slot)?;
    }

    // Table 5: imported_machines
    write_u32(&mut out, to_u32(view.imported_machines.len())?);
    for (slot, imported) in view.imported_machines.iter().enumerate() {
        check_str_ref(imported.package_name, string_count, slot)?;
        check_str_ref(imported.module_path, string_count, slot)?;
        check_str_ref(imported.declaration_name, string_count, slot)?;
        write_u32(&mut out, imported.package_name.raw());
        write_u32(&mut out, imported.module_path.raw());
        write_u32(&mut out, imported.declaration_name.raw());
        out.push(u8::from(imported.is_requirement_slot));
        let params = imported
            .parameters
            .checked_slice(view.parameters)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot))?;
        write_u32(&mut out, to_u32(params.len())?);
        for param in params {
            check_str_ref(param.name, string_count, slot)?;
            check_type_ref(param.param_type, type_count, slot)?;
            write_u32(&mut out, param.name.raw());
            write_u32(&mut out, param.param_type.raw());
            out.push(param.borrow_mode.wire_tag());
        }
        check_type_ref(imported.return_type, type_count, slot)?;
        write_u32(&mut out, imported.return_type.raw());
        let reaches = imported
            .declared_reaches
            .checked_slice(view.reach_names)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot))?;
        write_u32(&mut out, to_u32(reaches.len())?);
        for &reach_id in reaches {
            check_str_ref(reach_id, string_count, slot)?;
            write_u32(&mut out, reach_id.raw());
        }
        write_origin(&mut out, imported.origin, string_count, slot)?;
    }

    // Table 6: terms (strictly postorder)
    write_u32(&mut out, term_count);
    for (slot, &term) in view.terms.iter().enumerate() {
        let current_id = (slot + 1) as u32;
        match term {
            ChiTermKind::IntConst(value) => {
                out.push(1);
                write_i128(&mut out, value);
            }
            ChiTermKind::Param(param_index) => {
                out.push(2);
                write_u32(&mut out, param_index);
            }
            ChiTermKind::Result => {
                out.push(3);
            }
            ChiTermKind::SliceLength(inner) => {
                check_postorder_term(inner, current_id, slot)?;
                out.push(4);
                write_u32(&mut out, inner.raw());
            }
            ChiTermKind::Field { base, field_name } => {
                check_postorder_term(base, current_id, slot)?;
                check_str_ref(field_name, string_count, slot)?;
                out.push(5);
                write_u32(&mut out, base.raw());
                write_u32(&mut out, field_name.raw());
            }
            ChiTermKind::Binary { op, left, right } => {
                check_postorder_term(left, current_id, slot)?;
                check_postorder_term(right, current_id, slot)?;
                out.push(6);
                out.push(op.wire_tag());
                write_u32(&mut out, left.raw());
                write_u32(&mut out, right.raw());
            }
            ChiTermKind::Old(inner) => {
                check_postorder_term(inner, current_id, slot)?;
                out.push(7);
                write_u32(&mut out, inner.raw());
            }
        }
        write_origin(&mut out, view.term_origins[slot], string_count, slot)?;
    }

    // Table 7: props (strictly postorder)
    write_u32(&mut out, prop_count);
    for (slot, &prop) in view.props.iter().enumerate() {
        let current_id = (slot + 1) as u32;
        match prop {
            ChiPropKind::BoolConst(value) => {
                out.push(1);
                out.push(u8::from(value));
            }
            ChiPropKind::Compare { op, left, right } => {
                check_term_ref(left, term_count, slot)?;
                check_term_ref(right, term_count, slot)?;
                out.push(2);
                out.push(op.wire_tag());
                write_u32(&mut out, left.raw());
                write_u32(&mut out, right.raw());
            }
            ChiPropKind::And { left, right } => {
                check_postorder_prop(left, current_id, slot)?;
                check_postorder_prop(right, current_id, slot)?;
                out.push(3);
                write_u32(&mut out, left.raw());
                write_u32(&mut out, right.raw());
            }
            ChiPropKind::Or { left, right } => {
                check_postorder_prop(left, current_id, slot)?;
                check_postorder_prop(right, current_id, slot)?;
                out.push(4);
                write_u32(&mut out, left.raw());
                write_u32(&mut out, right.raw());
            }
            ChiPropKind::Not(inner) => {
                check_postorder_prop(inner, current_id, slot)?;
                out.push(5);
                write_u32(&mut out, inner.raw());
            }
            ChiPropKind::Implies {
                premise,
                conclusion,
            } => {
                check_postorder_prop(premise, current_id, slot)?;
                check_postorder_prop(conclusion, current_id, slot)?;
                out.push(6);
                write_u32(&mut out, premise.raw());
                write_u32(&mut out, conclusion.raw());
            }
        }
        write_origin(&mut out, view.prop_origins[slot], string_count, slot)?;
    }

    // Table 8: exprs (strictly postorder)
    write_u32(&mut out, expr_count);
    for (slot, &expr) in view.exprs.iter().enumerate() {
        let current_id = (slot + 1) as u32;
        match expr {
            ChiExprKind::ConstBool(value) => {
                out.push(1);
                out.push(u8::from(value));
            }
            ChiExprKind::ConstInt {
                value,
                scalar,
                secrecy,
                policy,
            } => {
                out.push(2);
                write_i128(&mut out, value);
                out.push(scalar.wire_tag());
                out.push(secrecy.wire_tag());
                out.push(policy.wire_tag());
            }
            ChiExprKind::ConstFloat { bits, scalar } => {
                out.push(3);
                write_u64(&mut out, bits);
                out.push(scalar.wire_tag());
            }
            ChiExprKind::Param(param_index) => {
                out.push(4);
                write_u32(&mut out, param_index);
            }
            ChiExprKind::Local(local_index) => {
                out.push(5);
                write_u32(&mut out, local_index);
            }
            ChiExprKind::Binary { op, left, right } => {
                check_postorder_expr(left, current_id, slot)?;
                check_postorder_expr(right, current_id, slot)?;
                out.push(6);
                out.push(op.wire_tag());
                write_u32(&mut out, left.raw());
                write_u32(&mut out, right.raw());
            }
            ChiExprKind::Unary { op, operand } => {
                check_postorder_expr(operand, current_id, slot)?;
                out.push(7);
                out.push(op.wire_tag());
                write_u32(&mut out, operand.raw());
            }
            ChiExprKind::Cast { operand, target } => {
                check_postorder_expr(operand, current_id, slot)?;
                check_type_ref(target, type_count, slot)?;
                out.push(8);
                write_u32(&mut out, operand.raw());
                write_u32(&mut out, target.raw());
            }
            ChiExprKind::Classify { operand } => {
                check_postorder_expr(operand, current_id, slot)?;
                out.push(9);
                write_u32(&mut out, operand.raw());
            }
            ChiExprKind::Declassify {
                operand,
                service_import,
            } => {
                check_postorder_expr(operand, current_id, slot)?;
                out.push(10);
                write_u32(&mut out, operand.raw());
                write_u32(&mut out, service_import);
            }
            ChiExprKind::Select {
                condition,
                when_true,
                when_false,
            } => {
                check_postorder_expr(condition, current_id, slot)?;
                check_postorder_expr(when_true, current_id, slot)?;
                check_postorder_expr(when_false, current_id, slot)?;
                out.push(11);
                write_u32(&mut out, condition.raw());
                write_u32(&mut out, when_true.raw());
                write_u32(&mut out, when_false.raw());
            }
            ChiExprKind::SliceLength { slice } => {
                check_postorder_expr(slice, current_id, slot)?;
                out.push(12);
                write_u32(&mut out, slice.raw());
            }
            ChiExprKind::IndexLoad { base, index } => {
                check_postorder_expr(base, current_id, slot)?;
                check_postorder_expr(index, current_id, slot)?;
                out.push(13);
                write_u32(&mut out, base.raw());
                write_u32(&mut out, index.raw());
            }
            ChiExprKind::Subslice {
                base,
                start,
                end,
                mutable,
            } => {
                check_postorder_expr(base, current_id, slot)?;
                check_postorder_expr(start, current_id, slot)?;
                check_postorder_expr(end, current_id, slot)?;
                out.push(14);
                write_u32(&mut out, base.raw());
                write_u32(&mut out, start.raw());
                write_u32(&mut out, end.raw());
                out.push(u8::from(mutable));
            }
            ChiExprKind::FieldRead { base, field_name } => {
                check_postorder_expr(base, current_id, slot)?;
                check_str_ref(field_name, string_count, slot)?;
                out.push(15);
                write_u32(&mut out, base.raw());
                write_u32(&mut out, field_name.raw());
            }
            ChiExprKind::BorrowPlace { base, mutable } => {
                check_postorder_expr(base, current_id, slot)?;
                out.push(16);
                write_u32(&mut out, base.raw());
                out.push(u8::from(mutable));
            }
            ChiExprKind::RecordLiteral {
                nominal_type,
                fields,
            } => {
                check_type_ref(nominal_type, type_count, slot)?;
                let inits = fields.checked_slice(view.field_inits).ok_or_else(|| {
                    ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                })?;
                out.push(17);
                write_u32(&mut out, nominal_type.raw());
                write_u32(&mut out, to_u32(inits.len())?);
                for init in inits {
                    check_str_ref(init.field_name, string_count, slot)?;
                    check_postorder_expr(init.value, current_id, slot)?;
                    write_u32(&mut out, init.field_name.raw());
                    write_u32(&mut out, init.value.raw());
                }
            }
            ChiExprKind::SumLiteral {
                nominal_type,
                case_name,
                payload,
            } => {
                check_type_ref(nominal_type, type_count, slot)?;
                check_str_ref(case_name, string_count, slot)?;
                out.push(18);
                write_u32(&mut out, nominal_type.raw());
                write_u32(&mut out, case_name.raw());
                match payload {
                    None => write_u32(&mut out, 0),
                    Some(payload_id) => {
                        check_postorder_expr(payload_id, current_id, slot)?;
                        write_u32(&mut out, payload_id.raw());
                    }
                }
            }
            ChiExprKind::ArrayLiteral {
                element_type,
                elements,
            } => {
                check_type_ref(element_type, type_count, slot)?;
                let elems = elements.checked_slice(view.expr_args).ok_or_else(|| {
                    ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                })?;
                out.push(19);
                write_u32(&mut out, element_type.raw());
                write_u32(&mut out, to_u32(elems.len())?);
                for &elem_id in elems {
                    check_postorder_expr(elem_id, current_id, slot)?;
                    write_u32(&mut out, elem_id.raw());
                }
            }
            ChiExprKind::Call { target, args } => {
                let arg_slice = args.checked_slice(view.expr_args).ok_or_else(|| {
                    ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                })?;
                out.push(20);
                write_call_target(&mut out, target);
                write_u32(&mut out, to_u32(arg_slice.len())?);
                for &arg_id in arg_slice {
                    check_postorder_expr(arg_id, current_id, slot)?;
                    write_u32(&mut out, arg_id.raw());
                }
            }
            ChiExprKind::SimdOp {
                op,
                args,
                lane_mask,
            } => {
                let arg_slice = args.checked_slice(view.expr_args).ok_or_else(|| {
                    ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                })?;
                out.push(21);
                out.push(op.wire_tag());
                write_u32(&mut out, lane_mask);
                write_u32(&mut out, to_u32(arg_slice.len())?);
                for &arg_id in arg_slice {
                    check_postorder_expr(arg_id, current_id, slot)?;
                    write_u32(&mut out, arg_id.raw());
                }
            }
            ChiExprKind::Move(operand) => {
                check_postorder_expr(operand, current_id, slot)?;
                out.push(22);
                write_u32(&mut out, operand.raw());
            }
        }
        write_origin(&mut out, view.expr_origins[slot], string_count, slot)?;
    }

    // Table 9: stmts (strictly postorder)
    write_u32(&mut out, stmt_count);
    for (slot, &stmt) in view.stmts.iter().enumerate() {
        let current_id = (slot + 1) as u32;
        match stmt {
            ChiStmtKind::Let {
                local_index,
                name,
                value_type,
                mutable,
                init,
            } => {
                check_str_ref(name, string_count, slot)?;
                check_type_ref(value_type, type_count, slot)?;
                check_expr_ref(init, expr_count, slot)?;
                out.push(1);
                write_u32(&mut out, local_index);
                write_u32(&mut out, name.raw());
                write_u32(&mut out, value_type.raw());
                out.push(u8::from(mutable));
                write_u32(&mut out, init.raw());
            }
            ChiStmtKind::AssignLocal { local_index, value } => {
                check_expr_ref(value, expr_count, slot)?;
                out.push(2);
                write_u32(&mut out, local_index);
                write_u32(&mut out, value.raw());
            }
            ChiStmtKind::AssignField {
                base,
                field_name,
                value,
            } => {
                check_expr_ref(base, expr_count, slot)?;
                check_str_ref(field_name, string_count, slot)?;
                check_expr_ref(value, expr_count, slot)?;
                out.push(3);
                write_u32(&mut out, base.raw());
                write_u32(&mut out, field_name.raw());
                write_u32(&mut out, value.raw());
            }
            ChiStmtKind::IndexStore { base, index, value } => {
                check_expr_ref(base, expr_count, slot)?;
                check_expr_ref(index, expr_count, slot)?;
                check_expr_ref(value, expr_count, slot)?;
                out.push(4);
                write_u32(&mut out, base.raw());
                write_u32(&mut out, index.raw());
                write_u32(&mut out, value.raw());
            }
            ChiStmtKind::ExprStmt { expr } => {
                check_expr_ref(expr, expr_count, slot)?;
                out.push(5);
                write_u32(&mut out, expr.raw());
            }
            ChiStmtKind::LocalMatch { scrutinee, arms } => {
                check_expr_ref(scrutinee, expr_count, slot)?;
                let arm_slice = arms.checked_slice(view.match_arms).ok_or_else(|| {
                    ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                })?;
                out.push(6);
                write_u32(&mut out, scrutinee.raw());
                write_u32(&mut out, to_u32(arm_slice.len())?);
                for arm in arm_slice {
                    match arm.pattern {
                        ChiPattern::Wildcard => {
                            out.push(1);
                        }
                        ChiPattern::BoolLiteral(value) => {
                            out.push(2);
                            out.push(u8::from(value));
                        }
                        ChiPattern::IntLiteral(value) => {
                            out.push(3);
                            write_i128(&mut out, value);
                        }
                        ChiPattern::SumCase {
                            case_name,
                            binding_local,
                        } => {
                            check_str_ref(case_name, string_count, slot)?;
                            out.push(4);
                            write_u32(&mut out, case_name.raw());
                            match binding_local {
                                None => out.push(0),
                                Some(local_idx) => {
                                    out.push(1);
                                    write_u32(&mut out, local_idx);
                                }
                            }
                        }
                    }
                    let nested =
                        arm.body_stmts
                            .checked_slice(view.stmt_lists)
                            .ok_or_else(|| {
                                ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                            })?;
                    write_u32(&mut out, to_u32(nested.len())?);
                    for &nested_id in nested {
                        check_postorder_stmt(nested_id, current_id, slot)?;
                        write_u32(&mut out, nested_id.raw());
                    }
                    match arm.result_expr {
                        None => write_u32(&mut out, 0),
                        Some(res_id) => {
                            check_expr_ref(res_id, expr_count, slot)?;
                            write_u32(&mut out, res_id.raw());
                        }
                    }
                    write_origin(&mut out, arm.origin, string_count, slot)?;
                }
            }
            ChiStmtKind::Return { value } => {
                out.push(7);
                match value {
                    None => write_u32(&mut out, 0),
                    Some(val_id) => {
                        check_expr_ref(val_id, expr_count, slot)?;
                        write_u32(&mut out, val_id.raw());
                    }
                }
            }
            ChiStmtKind::Transition { target, args } => {
                let arg_slice = args.checked_slice(view.expr_args).ok_or_else(|| {
                    ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                })?;
                out.push(8);
                write_call_target(&mut out, target);
                write_u32(&mut out, to_u32(arg_slice.len())?);
                for &arg_id in arg_slice {
                    check_expr_ref(arg_id, expr_count, slot)?;
                    write_u32(&mut out, arg_id.raw());
                }
            }
            ChiStmtKind::Crash { cause } => {
                out.push(9);
                out.push(cause.wire_tag());
            }
        }
        write_origin(&mut out, view.stmt_origins[slot], string_count, slot)?;
    }

    // Table 10: machines + entry_machine
    write_u32(&mut out, machine_count);
    match view.entry_machine {
        None => write_u32(&mut out, 0),
        Some(entry_idx) => {
            if entry_idx >= machine_count {
                return Err(ChiWireError::new(
                    ChiWireErrorKind::InvalidReference,
                    entry_idx as usize,
                ));
            }
            write_u32(&mut out, entry_idx + 1);
        }
    }
    for (slot, machine) in view.machines.iter().enumerate() {
        check_str_ref(machine.name, string_count, slot)?;
        write_u32(&mut out, machine.name.raw());
        out.push(u8::from(machine.is_public));
        match machine.parent_machine {
            None => write_u32(&mut out, 0),
            Some(parent_idx) => {
                if parent_idx >= machine_count {
                    return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, slot));
                }
                write_u32(&mut out, parent_idx + 1);
            }
        }
        let params = machine
            .parameters
            .checked_slice(view.parameters)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot))?;
        write_u32(&mut out, to_u32(params.len())?);
        for param in params {
            check_str_ref(param.name, string_count, slot)?;
            check_type_ref(param.param_type, type_count, slot)?;
            write_u32(&mut out, param.name.raw());
            write_u32(&mut out, param.param_type.raw());
            out.push(param.borrow_mode.wire_tag());
        }
        check_type_ref(machine.return_type, type_count, slot)?;
        write_u32(&mut out, machine.return_type.raw());

        let reqs = machine
            .requires
            .checked_slice(view.prop_lists)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot))?;
        write_u32(&mut out, to_u32(reqs.len())?);
        for &prop_id in reqs {
            check_prop_ref(prop_id, prop_count, slot)?;
            write_u32(&mut out, prop_id.raw());
        }

        let ens = machine
            .ensures
            .checked_slice(view.prop_lists)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot))?;
        write_u32(&mut out, to_u32(ens.len())?);
        for &prop_id in ens {
            check_prop_ref(prop_id, prop_count, slot)?;
            write_u32(&mut out, prop_id.raw());
        }

        let reaches = machine
            .reaches
            .checked_slice(view.reach_names)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot))?;
        write_u32(&mut out, to_u32(reaches.len())?);
        for &reach_id in reaches {
            check_str_ref(reach_id, string_count, slot)?;
            write_u32(&mut out, reach_id.raw());
        }

        let crashes = machine
            .crashes
            .checked_slice(view.crash_causes)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot))?;
        write_u32(&mut out, to_u32(crashes.len())?);
        for &cause in crashes {
            out.push(cause.wire_tag());
        }

        match machine.ranking {
            ChiRanking::None => {
                out.push(0);
            }
            ChiRanking::Term(term_id) => {
                check_term_ref(term_id, term_count, slot)?;
                out.push(1);
                write_u32(&mut out, term_id.raw());
            }
            ChiRanking::Lexicographic(range) => {
                let terms = range.checked_slice(view.term_lists).ok_or_else(|| {
                    ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot)
                })?;
                out.push(2);
                write_u32(&mut out, to_u32(terms.len())?);
                for &term_id in terms {
                    check_term_ref(term_id, term_count, slot)?;
                    write_u32(&mut out, term_id.raw());
                }
            }
        }

        let body = machine
            .body_stmts
            .checked_slice(view.stmt_lists)
            .ok_or_else(|| ChiWireError::new(ChiWireErrorKind::MalformedInputModule, slot))?;
        write_u32(&mut out, to_u32(body.len())?);
        for &stmt_id in body {
            check_stmt_ref(stmt_id, stmt_count, slot)?;
            write_u32(&mut out, stmt_id.raw());
        }

        write_origin(&mut out, machine.origin, string_count, slot)?;
    }

    Ok(out)
}

fn write_origin(
    out: &mut Vec<u8>,
    origin: ChiOrigin,
    string_count: u32,
    slot: usize,
) -> Result<(), ChiWireError> {
    match origin {
        ChiOrigin::None => {
            out.push(0);
        }
        ChiOrigin::SourceSpan {
            file_id,
            start_byte,
            byte_len,
        } => {
            out.push(1);
            write_u32(out, file_id);
            write_u32(out, start_byte);
            write_u32(out, byte_len);
        }
        ChiOrigin::GeneratorLocation {
            guest_pc,
            op_index,
            tag,
        } => {
            check_str_ref(tag, string_count, slot)?;
            out.push(2);
            write_u64(out, guest_pc);
            write_u32(out, op_index);
            write_u32(out, tag.raw());
        }
    }
    Ok(())
}

fn write_call_target(out: &mut Vec<u8>, target: ChiCallTarget) {
    match target {
        ChiCallTarget::LocalMachine(index) => {
            out.push(1);
            write_u32(out, index);
        }
        ChiCallTarget::ImportedMachine(index) => {
            out.push(2);
            write_u32(out, index);
        }
        ChiCallTarget::NestedMachine(index) => {
            out.push(3);
            write_u32(out, index);
        }
    }
}

#[inline]
fn to_u32(len: usize) -> Result<u32, ChiWireError> {
    u32::try_from(len).map_err(|_| ChiWireError::new(ChiWireErrorKind::CountOverflow, len))
}

#[inline]
fn write_u16(out: &mut Vec<u8>, value: u16) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[inline]
fn write_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[inline]
fn write_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[inline]
fn write_i128(out: &mut Vec<u8>, value: i128) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[inline]
fn check_str_ref(id: ChiStrId, string_count: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.raw() > string_count {
        return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, slot));
    }
    Ok(())
}

#[inline]
fn check_type_ref(id: ChiTypeId, type_count: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.is_none() || id.raw() > type_count {
        return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, slot));
    }
    Ok(())
}

#[inline]
fn check_term_ref(id: ChiTermId, term_count: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.is_none() || id.raw() > term_count {
        return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, slot));
    }
    Ok(())
}

#[inline]
fn check_prop_ref(id: ChiPropId, prop_count: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.is_none() || id.raw() > prop_count {
        return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, slot));
    }
    Ok(())
}

#[inline]
fn check_expr_ref(id: ChiExprId, expr_count: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.is_none() || id.raw() > expr_count {
        return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, slot));
    }
    Ok(())
}

#[inline]
fn check_stmt_ref(id: ChiStmtId, stmt_count: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.is_none() || id.raw() > stmt_count {
        return Err(ChiWireError::new(ChiWireErrorKind::InvalidReference, slot));
    }
    Ok(())
}

#[inline]
fn check_postorder_term(id: ChiTermId, current_id: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.is_none() || id.raw() >= current_id {
        return Err(ChiWireError::new(
            ChiWireErrorKind::PostorderViolation,
            slot,
        ));
    }
    Ok(())
}

#[inline]
fn check_postorder_prop(id: ChiPropId, current_id: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.is_none() || id.raw() >= current_id {
        return Err(ChiWireError::new(
            ChiWireErrorKind::PostorderViolation,
            slot,
        ));
    }
    Ok(())
}

#[inline]
fn check_postorder_expr(id: ChiExprId, current_id: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.is_none() || id.raw() >= current_id {
        return Err(ChiWireError::new(
            ChiWireErrorKind::PostorderViolation,
            slot,
        ));
    }
    Ok(())
}

#[inline]
fn check_postorder_stmt(id: ChiStmtId, current_id: u32, slot: usize) -> Result<(), ChiWireError> {
    if id.is_none() || id.raw() >= current_id {
        return Err(ChiWireError::new(
            ChiWireErrorKind::PostorderViolation,
            slot,
        ));
    }
    Ok(())
}
