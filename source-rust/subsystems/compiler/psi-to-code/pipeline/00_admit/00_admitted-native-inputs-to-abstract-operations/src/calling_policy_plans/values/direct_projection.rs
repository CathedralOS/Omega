// Direct zero-allocation projection between `CallingPolicySignature` /
// `BoundaryPlanResult` and `terminal_interpreter` storage, bypassing
// intermediate padded `BuildTimeValue` trees on the hot calling-policy path.

use super::super::CallingPolicySignature;
use super::super::build_time_decoding::{
    CALLBACK_FIELD_PATH_CAPACITY, CALLBACK_MATERIALIZATION_CAPACITY, PARAMETER_CAPACITY,
    VALUE_FIELD_CAPACITY, VALUE_SHAPE_CAPACITY,
};
use calling_conventions::{
    BoundaryEntryPlan, BoundaryNativeParameterOrigin, BoundaryNativeParameterShape,
    BoundaryPlanResult, BoundaryValueClass, CallPlan, CallbackMaterialization, CallingPolicy,
    EntryControl, EntryStack, IndirectPointerLocation, LayoutPlanId, LayoutSlotId, MachineRegime,
    MachineRegister, MachineState, MachineStateSet, NativeParameterId, NativePlace, Preemption,
    RegisterSet, StatePlan, StaticMachineBinderId, SystemVEightbyteClass, ValueClass,
    ValueLocation, ValuePlacement, ValueShape,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, ClosedScalarType, IntegerSign, IntegerValue,
    ScalarType, StructuralCaseId, StructuralTypeId,
};
use terminal_codec::ClosedTypeCatalog;
use terminal_interpreter::{
    TerminalBoundaryStorageValue, TerminalInstance, TerminalObservationRoot, TerminalProgram,
    TerminalScalarValue, TerminalStorageContents, TerminalStorageWalker,
    TerminalStructuralContents,
};
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
    StructuralTypeDeclaration, StructuralTypeShape,
};

const LOCATION_CAPACITY: usize = 16;
const REGISTER_CAPACITY: usize = 64;

fn label<'program>(
    program: &'program TerminalProgram<'_>,
    identity: terminal_psi::TerminalIdentityIndex,
) -> Result<&'program str, String> {
    program
        .module()
        .identities
        .text(identity)
        .ok_or_else(|| "Terminal vocabulary lost its declaration label".to_owned())
}

fn find_field<'program>(
    program: &'program TerminalProgram<'_>,
    fields: &'program [StructuralFieldDeclaration],
    name: &str,
    context: &str,
) -> Result<&'program StructuralFieldDeclaration, String> {
    let mut matching = fields.iter().filter(|field| {
        !field.relevance.is_erased() && label(program, field.identity).ok() == Some(name)
    });
    let selected = matching
        .next()
        .ok_or_else(|| format!("{context} carries no `{name}` field"))?;
    if matching.next().is_some() {
        return Err(format!("{context} repeats `{name}` field"));
    }
    Ok(selected)
}

fn find_case<'program>(
    program: &'program TerminalProgram<'_>,
    cases: &'program [StructuralCaseDeclaration],
    name: &str,
    context: &str,
) -> Result<&'program StructuralCaseDeclaration, String> {
    let mut matching = cases
        .iter()
        .filter(|case| label(program, case.identity).ok() == Some(name));
    let selected = matching
        .next()
        .ok_or_else(|| format!("{context} has no `{name}` case"))?;
    if matching.next().is_some() {
        return Err(format!("{context} has ambiguous `{name}` cases"));
    }
    Ok(selected)
}

fn record_fields<'program>(
    program: &'program TerminalProgram<'_>,
    structural_type: StructuralTypeId,
    context: &str,
) -> Result<&'program [StructuralFieldDeclaration], String> {
    let declaration = program
        .structural_type(structural_type)
        .ok_or_else(|| format!("{context} lost its structural declaration"))?;
    match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => Ok(fields),
        StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => Err(format!("{context} is not a record")),
    }
}

fn sum_cases<'program>(
    program: &'program TerminalProgram<'_>,
    structural_type: StructuralTypeId,
    context: &str,
) -> Result<&'program [StructuralCaseDeclaration], String> {
    let declaration = program
        .structural_type(structural_type)
        .ok_or_else(|| format!("{context} lost its structural declaration"))?;
    match &declaration.shape {
        StructuralTypeShape::Sum { cases } => Ok(cases),
        StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => Err(format!("{context} is not a sum")),
    }
}

fn fixed_array_parts(
    program: &TerminalProgram<'_>,
    structural_type: StructuralTypeId,
    context: &str,
) -> Result<(StructuralTypeId, usize), String> {
    let declaration = program
        .structural_type(structural_type)
        .ok_or_else(|| format!("{context} lost its structural declaration"))?;
    match &declaration.shape {
        StructuralTypeShape::FixedArray { element, length } => {
            let length = length
                .literal()
                .and_then(|value| usize::try_from(value).ok())
                .ok_or_else(|| format!("{context} array extent is not closed"))?;
            Ok((*element, length))
        }
        StructuralTypeShape::Record { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => Err(format!("{context} is not a fixed array")),
    }
}

fn structural_field_type(
    field: &StructuralFieldDeclaration,
    context: &str,
) -> Result<StructuralTypeId, String> {
    match field.field_type {
        StructuralFieldType::Structural(child) => Ok(child),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => Err(format!("{context} is not a structural field")),
    }
}

fn field_scalar_types(
    field: &StructuralFieldDeclaration,
    context: &str,
) -> Result<(ScalarType, ScalarType), String> {
    let scalar = field
        .field_type
        .scalar_type()
        .ok_or_else(|| format!("{context} is not plain scalar storage"))?;
    let stored = field
        .storage
        .as_ref()
        .and_then(|storage| storage.stored_scalar())
        .unwrap_or(scalar);
    Ok((scalar, stored))
}

fn encode_int_scalar(
    owner: &ClosedTypeCatalog,
    scalar: ScalarType,
    stored_scalar: ScalarType,
    raw_bits: u64,
) -> Result<TerminalStorageContents, String> {
    owner.scalar(stored_scalar).map_err(|error| {
        format!("Terminal stored scalar is not in its published type owner: {error:?}")
    })?;
    let closed = owner.scalar(scalar).map_err(|error| {
        format!("Terminal input scalar is not in its published type owner: {error:?}")
    })?;
    match (scalar, closed) {
        (ScalarType::Integer(raw), ClosedScalarType::Integer(integer)) if integer.bits() <= 64 => {
            let value = if integer.sign() == IntegerSign::Signed {
                IntegerValue::Signed(i128::from(raw_bits as i64))
            } else {
                IntegerValue::Unsigned(u128::from(raw_bits))
            };
            if !raw.admits(value) {
                return Err("Terminal input integer exceeds its declared range".into());
            }
            Ok(TerminalStorageContents::Scalar {
                value: TerminalScalarValue::Integer {
                    scalar_type: raw,
                    value,
                },
                stored_scalar,
            })
        }
        (
            ScalarType::Integer(_)
            | ScalarType::UnsizedBoolean
            | ScalarType::BooleanBits(_)
            | ScalarType::IeeeFloat(_)
            | ScalarType::Callable(_),
            ClosedScalarType::Integer(_)
            | ClosedScalarType::UnsizedBoolean
            | ClosedScalarType::BooleanBits(_)
            | ClosedScalarType::IeeeFloat(_)
            | ClosedScalarType::Callable(_),
        ) => Err("Terminal input scalar differs from its declared integer type".into()),
    }
}

fn encode_bool_scalar(
    owner: &ClosedTypeCatalog,
    scalar: ScalarType,
    stored_scalar: ScalarType,
    value: bool,
) -> Result<TerminalStorageContents, String> {
    owner.scalar(stored_scalar).map_err(|error| {
        format!("Terminal stored scalar is not in its published type owner: {error:?}")
    })?;
    let closed = owner.scalar(scalar).map_err(|error| {
        format!("Terminal input scalar is not in its published type owner: {error:?}")
    })?;
    match (scalar, closed) {
        (ScalarType::BooleanBits(width), ClosedScalarType::BooleanBits(_)) => {
            Ok(TerminalStorageContents::Scalar {
                value: TerminalScalarValue::BooleanBits(value, width),
                stored_scalar,
            })
        }
        (
            ScalarType::UnsizedBoolean
            | ScalarType::BooleanBits(_)
            | ScalarType::Integer(_)
            | ScalarType::IeeeFloat(_)
            | ScalarType::Callable(_),
            ClosedScalarType::UnsizedBoolean
            | ClosedScalarType::BooleanBits(_)
            | ClosedScalarType::Integer(_)
            | ClosedScalarType::IeeeFloat(_)
            | ClosedScalarType::Callable(_),
        ) => Err("Terminal input scalar differs from its declared boolean type".into()),
    }
}

fn push_int_field(
    owner: &ClosedTypeCatalog,
    field: &StructuralFieldDeclaration,
    value: u64,
    path: &mut Vec<Path>,
    out: &mut Vec<TerminalBoundaryStorageValue>,
    context: &str,
) -> Result<(), String> {
    let (scalar, stored) = field_scalar_types(field, context)?;
    let contents = encode_int_scalar(owner, scalar, stored, value)?;
    path.push(Path::Field(field.id));
    out.push(TerminalBoundaryStorageValue {
        path: path.clone(),
        contents,
    });
    path.pop();
    Ok(())
}

fn push_bool_field(
    owner: &ClosedTypeCatalog,
    field: &StructuralFieldDeclaration,
    value: bool,
    path: &mut Vec<Path>,
    out: &mut Vec<TerminalBoundaryStorageValue>,
    context: &str,
) -> Result<(), String> {
    let (scalar, stored) = field_scalar_types(field, context)?;
    let contents = encode_bool_scalar(owner, scalar, stored, value)?;
    path.push(Path::Field(field.id));
    out.push(TerminalBoundaryStorageValue {
        path: path.clone(),
        contents,
    });
    path.pop();
    Ok(())
}

fn sum_zero_case_is(
    program: &TerminalProgram<'_>,
    structural_type: StructuralTypeId,
    expected_name: &str,
) -> bool {
    let Some(declaration) = program.structural_type(structural_type) else {
        return false;
    };
    let Some((zero_case, _)) = declaration.shape.zero_case() else {
        return false;
    };
    label(program, zero_case.identity).ok() == Some(expected_name)
}

/// Encodes `signature` directly as sparse canonical leaf overrides applied on top
/// of a zero-initialized `BoundarySignature` argument, skipping untouched tail
/// slots of the fixed-capacity arrays.
///
/// Returns `Ok(None)` if the parameter type's zero-initialized defaults do not
/// match the canonical zero-padded signature layout, allowing the caller to fall
/// back to full `BuildTimeValue` projection.
pub(in super::super) fn encode_sparse_signature(
    program: &TerminalProgram<'_>,
    argument_index: u32,
    parameter_type: StructuralTypeId,
    signature: &CallingPolicySignature,
) -> Result<Option<TerminalStructuralContents>, String> {
    let native_formals = signature.native_parameters()?;
    let binder_rows = signature.callback_binders()?;
    let demands = &signature.callbacks.demands;
    for (label_name, count, capacity) in [
        (
            "parameters",
            signature.geometry.parameters.len(),
            PARAMETER_CAPACITY,
        ),
        (
            "shapes",
            signature.geometry.shapes.len(),
            VALUE_SHAPE_CAPACITY,
        ),
        (
            "fields",
            signature.geometry.fields.len(),
            VALUE_FIELD_CAPACITY,
        ),
        (
            "native parameters",
            native_formals.len(),
            PARAMETER_CAPACITY,
        ),
        (
            "callback binders",
            binder_rows.len(),
            CALLBACK_MATERIALIZATION_CAPACITY,
        ),
        (
            "callback demands",
            demands.len(),
            CALLBACK_MATERIALIZATION_CAPACITY,
        ),
    ] {
        if count > capacity {
            return Err(format!(
                "boundary signature has {count} {label_name}; calling policies currently support at most {capacity}"
            ));
        }
    }

    let owner = program.closed_types().map_err(|error| {
        format!("Terminal value requires its published closed type owner: {error:?}")
    })?;
    let root_fields = record_fields(program, parameter_type, "BoundarySignature")?;
    let shapes_field = find_field(program, root_fields, "shapes", "BoundarySignature")?;
    let shape_count_field = find_field(program, root_fields, "shape_count", "BoundarySignature")?;
    let fields_field = find_field(program, root_fields, "fields", "BoundarySignature")?;
    let field_count_field = find_field(program, root_fields, "field_count", "BoundarySignature")?;
    let parameters_field = find_field(program, root_fields, "parameters", "BoundarySignature")?;
    let parameter_count_field =
        find_field(program, root_fields, "parameter_count", "BoundarySignature")?;
    let native_parameters_field = find_field(
        program,
        root_fields,
        "native_parameters",
        "BoundarySignature",
    )?;
    let native_parameter_count_field = find_field(
        program,
        root_fields,
        "native_parameter_count",
        "BoundarySignature",
    )?;
    let callback_binders_field = find_field(
        program,
        root_fields,
        "callback_binders",
        "BoundarySignature",
    )?;
    let callback_binder_count_field = find_field(
        program,
        root_fields,
        "callback_binder_count",
        "BoundarySignature",
    )?;
    let callback_demands_field = find_field(
        program,
        root_fields,
        "callback_demands",
        "BoundarySignature",
    )?;
    let callback_demand_count_field = find_field(
        program,
        root_fields,
        "callback_demand_count",
        "BoundarySignature",
    )?;
    let has_result_field = find_field(program, root_fields, "has_result", "BoundarySignature")?;
    let result_field = find_field(program, root_fields, "result", "BoundarySignature")?;

    let (shape_elem_type, shapes_len) = fixed_array_parts(
        program,
        structural_field_type(shapes_field, "BoundarySignature.shapes")?,
        "BoundarySignature.shapes",
    )?;
    let (field_elem_type, fields_len) = fixed_array_parts(
        program,
        structural_field_type(fields_field, "BoundarySignature.fields")?,
        "BoundarySignature.fields",
    )?;
    let (parameter_element_type, params_len) = fixed_array_parts(
        program,
        structural_field_type(parameters_field, "BoundarySignature.parameters")?,
        "BoundarySignature.parameters",
    )?;
    let (native_param_elem_type, native_params_len) = fixed_array_parts(
        program,
        structural_field_type(
            native_parameters_field,
            "BoundarySignature.native_parameters",
        )?,
        "BoundarySignature.native_parameters",
    )?;
    let (binder_elem_type, binders_len) = fixed_array_parts(
        program,
        structural_field_type(callback_binders_field, "BoundarySignature.callback_binders")?,
        "BoundarySignature.callback_binders",
    )?;
    let (demand_elem_type, demands_len) = fixed_array_parts(
        program,
        structural_field_type(callback_demands_field, "BoundarySignature.callback_demands")?,
        "BoundarySignature.callback_demands",
    )?;
    if shapes_len != VALUE_SHAPE_CAPACITY
        || fields_len != VALUE_FIELD_CAPACITY
        || params_len != PARAMETER_CAPACITY
        || native_params_len != PARAMETER_CAPACITY
        || binders_len != CALLBACK_MATERIALIZATION_CAPACITY
        || demands_len != CALLBACK_MATERIALIZATION_CAPACITY
    {
        return Ok(None);
    }

    let shape_fields = record_fields(program, shape_elem_type, "ValueShape")?;
    let shape_class_field = find_field(program, shape_fields, "class", "ValueShape")?;
    let shape_class_type = structural_field_type(shape_class_field, "ValueShape.class")?;
    let shape_byte_size_field = find_field(program, shape_fields, "byte_size", "ValueShape")?;
    let shape_alignment_field = find_field(program, shape_fields, "alignment", "ValueShape")?;

    let native_param_fields =
        record_fields(program, native_param_elem_type, "NativeParameterIdentity")?;
    let np_identity_field = find_field(
        program,
        native_param_fields,
        "identity",
        "NativeParameterIdentity",
    )?;
    let np_ordinal_field = find_field(
        program,
        native_param_fields,
        "native_ordinal",
        "NativeParameterIdentity",
    )?;
    let np_origin_field = find_field(
        program,
        native_param_fields,
        "origin",
        "NativeParameterIdentity",
    )?;
    let np_origin_type = structural_field_type(np_origin_field, "NativeParameterIdentity.origin")?;
    let np_shape_field = find_field(
        program,
        native_param_fields,
        "shape",
        "NativeParameterIdentity",
    )?;
    let np_shape_type = structural_field_type(np_shape_field, "NativeParameterIdentity.shape")?;

    let demand_fields = record_fields(program, demand_elem_type, "NativeCallbackDemandIdentity")?;
    let demand_dest_field = find_field(
        program,
        demand_fields,
        "destination",
        "NativeCallbackDemandIdentity",
    )?;
    let demand_dest_type = structural_field_type(
        demand_dest_field,
        "NativeCallbackDemandIdentity.destination",
    )?;
    let demand_req_field = find_field(
        program,
        demand_fields,
        "requirement",
        "NativeCallbackDemandIdentity",
    )?;

    // Verify zero-initialized defaults of every sum type inside the fixed arrays
    // match the canonical zero-padded tail values of `encode_calling_policy_signature`.
    if !sum_zero_case_is(program, shape_class_type, "Integer")
        || !sum_zero_case_is(program, np_origin_type, "SemanticFormal")
        || !sum_zero_case_is(program, np_shape_type, "Semantic")
        || !sum_zero_case_is(program, demand_dest_type, "Parameter")
    {
        return Ok(None);
    }

    let mut values = Vec::with_capacity(
        8 + signature.geometry.shapes.len() * 4
            + signature.geometry.fields.len() * 2
            + signature.geometry.parameters.len()
            + native_formals.len() * 6
            + binder_rows.len() * 2
            + demands.len() * 4,
    );
    let mut path = Vec::with_capacity(8);

    // 1. shapes[0..shape_count] + shape_count
    if !signature.geometry.shapes.is_empty() {
        push_int_field(
            owner,
            shape_count_field,
            signature.geometry.shapes.len() as u64,
            &mut path,
            &mut values,
            "BoundarySignature.shape_count",
        )?;
        let shape_cases = sum_cases(program, shape_class_type, "ValueClass")?;
        path.push(Path::Field(shapes_field.id));
        for (index, shape) in signature.geometry.shapes.iter().enumerate() {
            path.push(Path::FixedIndex(index as u64));
            if shape.byte_size != 0 {
                push_int_field(
                    owner,
                    shape_byte_size_field,
                    u64::from(shape.byte_size),
                    &mut path,
                    &mut values,
                    "ValueShape.byte_size",
                )?;
            }
            if shape.alignment != 0 {
                push_int_field(
                    owner,
                    shape_alignment_field,
                    u64::from(shape.alignment),
                    &mut path,
                    &mut values,
                    "ValueShape.alignment",
                )?;
            }
            match shape.class {
                BoundaryValueClass::Integer => {}
                BoundaryValueClass::Float => {
                    let case = find_case(program, shape_cases, "Float", "ValueClass")?;
                    path.push(Path::Field(shape_class_field.id));
                    values.push(TerminalBoundaryStorageValue {
                        path: path.clone(),
                        contents: TerminalStorageContents::Case(case.id),
                    });
                    path.pop();
                }
                BoundaryValueClass::Reference => {
                    let case = find_case(program, shape_cases, "Reference", "ValueClass")?;
                    path.push(Path::Field(shape_class_field.id));
                    values.push(TerminalBoundaryStorageValue {
                        path: path.clone(),
                        contents: TerminalStorageContents::Case(case.id),
                    });
                    path.pop();
                }
                BoundaryValueClass::FixedArray {
                    element,
                    length,
                    element_stride: _,
                } => {
                    let case = find_case(program, shape_cases, "FixedArray", "ValueClass")?;
                    let elem_field = find_field(program, &case.fields, "element", "FixedArray")?;
                    let len_field = find_field(program, &case.fields, "length", "FixedArray")?;
                    path.push(Path::Field(shape_class_field.id));
                    values.push(TerminalBoundaryStorageValue {
                        path: path.clone(),
                        contents: TerminalStorageContents::Case(case.id),
                    });
                    path.push(Path::Case(case.id));
                    push_int_field(
                        owner,
                        elem_field,
                        u64::from(element),
                        &mut path,
                        &mut values,
                        "FixedArray.element",
                    )?;
                    push_int_field(
                        owner,
                        len_field,
                        u64::from(length),
                        &mut path,
                        &mut values,
                        "FixedArray.length",
                    )?;
                    path.pop();
                    path.pop();
                }
                BoundaryValueClass::Record {
                    first_field,
                    field_count,
                } => {
                    let case = find_case(program, shape_cases, "Record", "ValueClass")?;
                    let first_f = find_field(program, &case.fields, "first_field", "Record")?;
                    let count_f = find_field(program, &case.fields, "field_count", "Record")?;
                    path.push(Path::Field(shape_class_field.id));
                    values.push(TerminalBoundaryStorageValue {
                        path: path.clone(),
                        contents: TerminalStorageContents::Case(case.id),
                    });
                    path.push(Path::Case(case.id));
                    push_int_field(
                        owner,
                        first_f,
                        u64::from(first_field),
                        &mut path,
                        &mut values,
                        "Record.first_field",
                    )?;
                    push_int_field(
                        owner,
                        count_f,
                        u64::from(field_count),
                        &mut path,
                        &mut values,
                        "Record.field_count",
                    )?;
                    path.pop();
                    path.pop();
                }
            }
            path.pop();
        }
        path.pop();
    }

    // 2. fields[0..field_count] + field_count
    if !signature.geometry.fields.is_empty() {
        push_int_field(
            owner,
            field_count_field,
            signature.geometry.fields.len() as u64,
            &mut path,
            &mut values,
            "BoundarySignature.field_count",
        )?;
        let field_fields = record_fields(program, field_elem_type, "ValueField")?;
        let vf_shape_field = find_field(program, field_fields, "shape", "ValueField")?;
        let vf_offset_field = find_field(program, field_fields, "byte_offset", "ValueField")?;
        path.push(Path::Field(fields_field.id));
        for (index, field_row) in signature.geometry.fields.iter().enumerate() {
            path.push(Path::FixedIndex(index as u64));
            if field_row.shape != 0 {
                push_int_field(
                    owner,
                    vf_shape_field,
                    u64::from(field_row.shape),
                    &mut path,
                    &mut values,
                    "ValueField.shape",
                )?;
            }
            if field_row.byte_offset != 0 {
                push_int_field(
                    owner,
                    vf_offset_field,
                    u64::from(field_row.byte_offset),
                    &mut path,
                    &mut values,
                    "ValueField.byte_offset",
                )?;
            }
            path.pop();
        }
        path.pop();
    }

    // 3. parameters[0..parameter_count] + parameter_count
    if !signature.geometry.parameters.is_empty() {
        push_int_field(
            owner,
            parameter_count_field,
            signature.geometry.parameters.len() as u64,
            &mut path,
            &mut values,
            "BoundarySignature.parameter_count",
        )?;
        let parameter_declaration = program
            .structural_type(parameter_element_type)
            .ok_or("BoundarySignature.parameters element type missing")?;
        let StructuralTypeShape::PrimitiveScalar(param_scalar) = parameter_declaration.shape else {
            return Ok(None);
        };
        path.push(Path::Field(parameters_field.id));
        for (index, &param_root) in signature.geometry.parameters.iter().enumerate() {
            if param_root != 0 {
                path.push(Path::FixedIndex(index as u64));
                values.push(TerminalBoundaryStorageValue {
                    path: path.clone(),
                    contents: encode_int_scalar(
                        owner,
                        param_scalar,
                        param_scalar,
                        u64::from(param_root),
                    )?,
                });
                path.pop();
            }
        }
        path.pop();
    }

    // 4. native_parameters[0..native_parameter_count] + native_parameter_count
    if !native_formals.is_empty() {
        push_int_field(
            owner,
            native_parameter_count_field,
            native_formals.len() as u64,
            &mut path,
            &mut values,
            "BoundarySignature.native_parameter_count",
        )?;
        let origin_cases = sum_cases(program, np_origin_type, "NativeParameterOrigin")?;
        let shape_cases = sum_cases(program, np_shape_type, "NativeParameterShape")?;
        path.push(Path::Field(native_parameters_field.id));
        for (index, row) in native_formals.iter().enumerate() {
            path.push(Path::FixedIndex(index as u64));
            if row.identity.get() != 0 {
                push_int_field(
                    owner,
                    np_identity_field,
                    row.identity.get(),
                    &mut path,
                    &mut values,
                    "NativeParameterIdentity.identity",
                )?;
            }
            if row.native_ordinal != 0 {
                push_int_field(
                    owner,
                    np_ordinal_field,
                    u64::from(row.native_ordinal),
                    &mut path,
                    &mut values,
                    "NativeParameterIdentity.native_ordinal",
                )?;
            }
            match row.origin {
                BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal } => {
                    if formal_ordinal != 0 {
                        let case = find_case(
                            program,
                            origin_cases,
                            "SemanticFormal",
                            "NativeParameterOrigin",
                        )?;
                        let formal_field =
                            find_field(program, &case.fields, "formal_ordinal", "SemanticFormal")?;
                        path.push(Path::Field(np_origin_field.id));
                        path.push(Path::Case(case.id));
                        push_int_field(
                            owner,
                            formal_field,
                            u64::from(formal_ordinal),
                            &mut path,
                            &mut values,
                            "SemanticFormal.formal_ordinal",
                        )?;
                        path.pop();
                        path.pop();
                    }
                }
                BoundaryNativeParameterOrigin::PrivateCallback {
                    binder,
                    requirement,
                } => {
                    let case = find_case(
                        program,
                        origin_cases,
                        "PrivateCallback",
                        "NativeParameterOrigin",
                    )?;
                    let binder_field =
                        find_field(program, &case.fields, "binder", "PrivateCallback")?;
                    let req_field =
                        find_field(program, &case.fields, "requirement", "PrivateCallback")?;
                    path.push(Path::Field(np_origin_field.id));
                    values.push(TerminalBoundaryStorageValue {
                        path: path.clone(),
                        contents: TerminalStorageContents::Case(case.id),
                    });
                    path.push(Path::Case(case.id));
                    push_int_field(
                        owner,
                        binder_field,
                        binder.get(),
                        &mut path,
                        &mut values,
                        "PrivateCallback.binder",
                    )?;
                    push_int_field(
                        owner,
                        req_field,
                        requirement.get(),
                        &mut path,
                        &mut values,
                        "PrivateCallback.requirement",
                    )?;
                    path.pop();
                    path.pop();
                }
            }
            match row.shape {
                BoundaryNativeParameterShape::Semantic(root) => {
                    if root != 0 {
                        let case =
                            find_case(program, shape_cases, "Semantic", "NativeParameterShape")?;
                        let root_field = find_field(program, &case.fields, "root", "Semantic")?;
                        path.push(Path::Field(np_shape_field.id));
                        path.push(Path::Case(case.id));
                        push_int_field(
                            owner,
                            root_field,
                            u64::from(root),
                            &mut path,
                            &mut values,
                            "Semantic.root",
                        )?;
                        path.pop();
                        path.pop();
                    }
                }
                BoundaryNativeParameterShape::TargetFunctionPointer {
                    byte_size,
                    alignment,
                } => {
                    let case = find_case(
                        program,
                        shape_cases,
                        "TargetFunctionPointer",
                        "NativeParameterShape",
                    )?;
                    let size_field =
                        find_field(program, &case.fields, "byte_size", "TargetFunctionPointer")?;
                    let align_field =
                        find_field(program, &case.fields, "alignment", "TargetFunctionPointer")?;
                    path.push(Path::Field(np_shape_field.id));
                    values.push(TerminalBoundaryStorageValue {
                        path: path.clone(),
                        contents: TerminalStorageContents::Case(case.id),
                    });
                    path.push(Path::Case(case.id));
                    push_int_field(
                        owner,
                        size_field,
                        u64::from(byte_size),
                        &mut path,
                        &mut values,
                        "TargetFunctionPointer.byte_size",
                    )?;
                    push_int_field(
                        owner,
                        align_field,
                        u64::from(alignment),
                        &mut path,
                        &mut values,
                        "TargetFunctionPointer.alignment",
                    )?;
                    path.pop();
                    path.pop();
                }
            }
            path.pop();
        }
        path.pop();
    }

    // 5. callback_binders[0..callback_binder_count] + callback_binder_count
    if !binder_rows.is_empty() {
        push_int_field(
            owner,
            callback_binder_count_field,
            binder_rows.len() as u64,
            &mut path,
            &mut values,
            "BoundarySignature.callback_binder_count",
        )?;
        let binder_fields = record_fields(program, binder_elem_type, "CallbackBinderIdentity")?;
        let cb_binder_field =
            find_field(program, binder_fields, "binder", "CallbackBinderIdentity")?;
        let cb_req_field = find_field(
            program,
            binder_fields,
            "requirement",
            "CallbackBinderIdentity",
        )?;
        path.push(Path::Field(callback_binders_field.id));
        for (index, row) in binder_rows.iter().enumerate() {
            path.push(Path::FixedIndex(index as u64));
            if row.binder.get() != 0 {
                push_int_field(
                    owner,
                    cb_binder_field,
                    row.binder.get(),
                    &mut path,
                    &mut values,
                    "CallbackBinderIdentity.binder",
                )?;
            }
            if row.requirement.get() != 0 {
                push_int_field(
                    owner,
                    cb_req_field,
                    row.requirement.get(),
                    &mut path,
                    &mut values,
                    "CallbackBinderIdentity.requirement",
                )?;
            }
            path.pop();
        }
        path.pop();
    }

    // 6. callback_demands[0..callback_demand_count] + callback_demand_count
    if !demands.is_empty() {
        push_int_field(
            owner,
            callback_demand_count_field,
            demands.len() as u64,
            &mut path,
            &mut values,
            "BoundarySignature.callback_demand_count",
        )?;
        let place_cases = sum_cases(program, demand_dest_type, "NativePlace")?;
        path.push(Path::Field(callback_demands_field.id));
        for (index, row) in demands.iter().enumerate() {
            path.push(Path::FixedIndex(index as u64));
            if row.requirement.get() != 0 {
                push_int_field(
                    owner,
                    demand_req_field,
                    row.requirement.get(),
                    &mut path,
                    &mut values,
                    "NativeCallbackDemandIdentity.requirement",
                )?;
            }
            match &row.destination {
                NativePlace::Parameter(parameter) => {
                    if parameter.get() != 0 {
                        let case = find_case(program, place_cases, "Parameter", "NativePlace")?;
                        let param_f = find_field(
                            program,
                            &case.fields,
                            "parameter",
                            "NativePlace::Parameter",
                        )?;
                        path.push(Path::Field(demand_dest_field.id));
                        path.push(Path::Case(case.id));
                        push_int_field(
                            owner,
                            param_f,
                            parameter.get(),
                            &mut path,
                            &mut values,
                            "NativePlace::Parameter.parameter",
                        )?;
                        path.pop();
                        path.pop();
                    }
                }
                NativePlace::Field {
                    parameter,
                    layout,
                    field_path,
                } => {
                    if field_path.len() > CALLBACK_FIELD_PATH_CAPACITY {
                        return Err(format!(
                            "callback destination field_path has {} slots; calling policies currently support at most {CALLBACK_FIELD_PATH_CAPACITY}",
                            field_path.len()
                        ));
                    }
                    let case = find_case(program, place_cases, "Field", "NativePlace")?;
                    let param_f =
                        find_field(program, &case.fields, "parameter", "NativePlace::Field")?;
                    let layout_f =
                        find_field(program, &case.fields, "layout", "NativePlace::Field")?;
                    let fp_f =
                        find_field(program, &case.fields, "field_path", "NativePlace::Field")?;
                    let fp_count_f = find_field(
                        program,
                        &case.fields,
                        "field_path_count",
                        "NativePlace::Field",
                    )?;
                    let (slot_elem_type, slot_len) = fixed_array_parts(
                        program,
                        structural_field_type(fp_f, "NativePlace::Field.field_path")?,
                        "NativePlace::Field.field_path",
                    )?;
                    if slot_len != CALLBACK_FIELD_PATH_CAPACITY {
                        return Ok(None);
                    }
                    let slot_declaration = program
                        .structural_type(slot_elem_type)
                        .ok_or("NativePlace::Field.field_path element type missing")?;
                    let StructuralTypeShape::PrimitiveScalar(slot_scalar) = slot_declaration.shape
                    else {
                        return Ok(None);
                    };
                    path.push(Path::Field(demand_dest_field.id));
                    values.push(TerminalBoundaryStorageValue {
                        path: path.clone(),
                        contents: TerminalStorageContents::Case(case.id),
                    });
                    path.push(Path::Case(case.id));
                    push_int_field(
                        owner,
                        param_f,
                        parameter.get(),
                        &mut path,
                        &mut values,
                        "NativePlace::Field.parameter",
                    )?;
                    push_int_field(
                        owner,
                        layout_f,
                        layout.get(),
                        &mut path,
                        &mut values,
                        "NativePlace::Field.layout",
                    )?;
                    push_int_field(
                        owner,
                        fp_count_f,
                        field_path.len() as u64,
                        &mut path,
                        &mut values,
                        "NativePlace::Field.field_path_count",
                    )?;
                    path.push(Path::Field(fp_f.id));
                    for (slot_index, slot) in field_path.iter().enumerate() {
                        if slot.get() != 0 {
                            path.push(Path::FixedIndex(slot_index as u64));
                            values.push(TerminalBoundaryStorageValue {
                                path: path.clone(),
                                contents: encode_int_scalar(
                                    owner,
                                    slot_scalar,
                                    slot_scalar,
                                    slot.get(),
                                )?,
                            });
                            path.pop();
                        }
                    }
                    path.pop();
                    path.pop();
                    path.pop();
                }
            }
            path.pop();
        }
        path.pop();
    }

    // 7. has_result + result
    if let Some(result_root) = signature.geometry.result {
        push_bool_field(
            owner,
            has_result_field,
            true,
            &mut path,
            &mut values,
            "BoundarySignature.has_result",
        )?;
        if result_root != 0 {
            push_int_field(
                owner,
                result_field,
                u64::from(result_root),
                &mut path,
                &mut values,
                "BoundarySignature.result",
            )?;
        }
    }

    if values.len() > 1 && !values.is_sorted_by(|left, right| left.path <= right.path) {
        values.sort_unstable_by(|left, right| left.path.cmp(&right.path));
    }
    Ok(Some(TerminalStructuralContents {
        argument_index,
        values,
    }))
}

// --- Direct zero-copy `BoundaryPlanResult` decoding from `TerminalStorageWalker` ---

fn max_retained_cells(
    program: &TerminalProgram<'_>,
    structural_type: StructuralTypeId,
    depth: u8,
) -> Option<u64> {
    if depth == 0 {
        return None;
    }
    let declaration = program.structural_type(structural_type)?;
    match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => {
            let mut total = 1u64;
            for field in fields {
                if field.relevance.is_erased() {
                    return None;
                }
                let child = match field.field_type {
                    StructuralFieldType::Structural(child) => {
                        max_retained_cells(program, child, depth - 1)?
                    }
                    StructuralFieldType::Scalar(_)
                    | StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_)
                    | StructuralFieldType::IeeeFloat(_) => 1,
                    StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
                    | StructuralFieldType::Erased { .. } => return None,
                };
                total = total.checked_add(child)?;
            }
            Some(total)
        }
        StructuralTypeShape::Sum { cases } => {
            let mut worst = 1u64;
            for case in cases {
                let mut case_total = 1u64;
                for field in &case.fields {
                    if field.relevance.is_erased() {
                        return None;
                    }
                    let child = match field.field_type {
                        StructuralFieldType::Structural(child) => {
                            max_retained_cells(program, child, depth - 1)?
                        }
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_) => 1,
                        StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Erased { .. } => return None,
                    };
                    case_total = case_total.checked_add(child)?;
                }
                if case_total > worst {
                    worst = case_total;
                }
            }
            Some(worst)
        }
        StructuralTypeShape::FixedArray { element, length } => {
            let len = length.literal()?;
            let elem_cells = max_retained_cells(program, *element, depth - 1)?;
            1u64.checked_add(len.checked_mul(elem_cells)?)
        }
        StructuralTypeShape::PrimitiveScalar(_) => Some(1),
        StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

struct DirectReader<'a, 'instance, 'artifact> {
    program: &'a TerminalProgram<'artifact>,
    owner: &'a ClosedTypeCatalog,
    walker: TerminalStorageWalker<'instance, 'artifact>,
}

impl<'a, 'instance, 'artifact> DirectReader<'a, 'instance, 'artifact> {
    fn observe_scalar(
        &self,
        fields: &[StructuralFieldDeclaration],
        field: &StructuralFieldDeclaration,
        payload: bool,
        context: &str,
    ) -> Result<TerminalScalarValue, String> {
        match self
            .walker
            .observe_scalar_field(fields, field, payload)
            .map_err(|error| format!("{context}: {error:?}"))?
        {
            TerminalStorageContents::Scalar { value, .. } => Ok(value),
            TerminalStorageContents::Case(_)
            | TerminalStorageContents::Bytes(_)
            | TerminalStorageContents::Elements { .. } => {
                Err(format!("{context} is not a scalar value"))
            }
        }
    }

    fn read_uint(
        &self,
        fields: &[StructuralFieldDeclaration],
        name: &str,
        payload: bool,
        context: &str,
    ) -> Result<u64, String> {
        let field = find_field(self.program, fields, name, context)?;
        let value = self.observe_scalar(fields, field, payload, context)?;
        self.scalar_to_u64(value, context)
    }

    fn scalar_to_u64(&self, value: TerminalScalarValue, context: &str) -> Result<u64, String> {
        match value {
            TerminalScalarValue::Integer { value, scalar_type } => {
                if scalar_type.width().is_some() {
                    let integer = self.owner.integer(scalar_type).map_err(|error| {
                        format!(
                            "Terminal result scalar is not in its published type owner: {error:?}"
                        )
                    })?;
                    if integer.bits() > 64 {
                        return Err(format!("{context} exceeds 64-bit integer vocabulary"));
                    }
                }
                match value {
                    IntegerValue::Signed(v) => i64::try_from(v)
                        .map(|n| n as u64)
                        .map_err(|_| format!("{context} signed integer exceeds i64")),
                    IntegerValue::Unsigned(v) => u64::try_from(v)
                        .map_err(|_| format!("{context} unsigned integer exceeds u64")),
                }
            }
            TerminalScalarValue::UnsizedBoolean(_)
            | TerminalScalarValue::BooleanBits(_, _)
            | TerminalScalarValue::IeeeFloat(_)
            | TerminalScalarValue::UndeterminedNaN(_)
            | TerminalScalarValue::Callable { .. }
            | TerminalScalarValue::WideInteger { .. }
            | TerminalScalarValue::HostAddress { .. } => {
                Err(format!("{context} is not an integer"))
            }
        }
    }

    fn read_u8(
        &self,
        fields: &[StructuralFieldDeclaration],
        name: &str,
        payload: bool,
        context: &str,
    ) -> Result<u8, String> {
        let value = self.read_uint(fields, name, payload, context)?;
        u8::try_from(value).map_err(|_| format!("{context} {value} is outside u8 range"))
    }

    fn read_u16(
        &self,
        fields: &[StructuralFieldDeclaration],
        name: &str,
        payload: bool,
        context: &str,
    ) -> Result<u16, String> {
        let value = self.read_uint(fields, name, payload, context)?;
        u16::try_from(value).map_err(|_| format!("{context} {value} is outside u16 range"))
    }

    fn read_u32(
        &self,
        fields: &[StructuralFieldDeclaration],
        name: &str,
        payload: bool,
        context: &str,
    ) -> Result<u32, String> {
        let value = self.read_uint(fields, name, payload, context)?;
        u32::try_from(value).map_err(|_| format!("{context} {value} is outside u32 range"))
    }

    fn read_bool(
        &self,
        fields: &[StructuralFieldDeclaration],
        name: &str,
        payload: bool,
        context: &str,
    ) -> Result<bool, String> {
        let field = find_field(self.program, fields, name, context)?;
        match self.observe_scalar(fields, field, payload, context)? {
            TerminalScalarValue::BooleanBits(value, _) => Ok(value),
            TerminalScalarValue::UnsizedBoolean(_)
            | TerminalScalarValue::Integer { .. }
            | TerminalScalarValue::IeeeFloat(_)
            | TerminalScalarValue::UndeterminedNaN(_)
            | TerminalScalarValue::Callable { .. }
            | TerminalScalarValue::WideInteger { .. }
            | TerminalScalarValue::HostAddress { .. } => Err(format!("{context} is not a bool")),
        }
    }

    fn read_sum_case<'p>(
        &self,
        structural_type: StructuralTypeId,
        context: &str,
    ) -> Result<(&'p str, &'p StructuralCaseDeclaration), String>
    where
        'a: 'p,
    {
        let cases = sum_cases(self.program, structural_type, context)?;
        let selected = self
            .walker
            .observe_sum_case(structural_type)
            .map_err(|error| format!("{context} tag: {error:?}"))?;
        let case = cases
            .iter()
            .find(|candidate| candidate.id == selected)
            .ok_or_else(|| format!("{context} case is outside its declaration"))?;
        let variant = label(self.program, case.identity)?;
        Ok((variant, case))
    }

    fn in_field<T>(
        &mut self,
        fields: &[StructuralFieldDeclaration],
        name: &str,
        payload_case: Option<StructuralCaseId>,
        context: &str,
        f: impl FnOnce(&mut Self, StructuralTypeId) -> Result<T, String>,
    ) -> Result<T, String> {
        let field = find_field(self.program, fields, name, context)?;
        let child = structural_field_type(field, context)?;
        if let Some(case_id) = payload_case {
            self.walker.push_case(case_id);
        }
        self.walker.push_field(field.identity);
        let result = f(self, child);
        self.walker.pop();
        if payload_case.is_some() {
            self.walker.pop();
        }
        result
    }

    fn read_counted_array<T>(
        &mut self,
        fields: &[StructuralFieldDeclaration],
        array_field_name: &str,
        count: u64,
        capacity: usize,
        payload_case: Option<StructuralCaseId>,
        context: &str,
        mut decode_elem: impl FnMut(&mut Self, StructuralTypeId) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        if count > capacity as u64 {
            return Err(format!("{context} count {count} is outside 0..={capacity}"));
        }
        let count = count as usize;
        self.in_field(
            fields,
            array_field_name,
            payload_case,
            context,
            |reader, array_type| {
                let (elem_type, len) = fixed_array_parts(reader.program, array_type, context)?;
                if count > len {
                    return Err(format!(
                        "{context} count is {count}, but the value carries only {len} cells"
                    ));
                }
                let mut items = Vec::with_capacity(count);
                for ordinal in 0..count {
                    reader.walker.push_index(ordinal as u64);
                    let item = decode_elem(reader, elem_type);
                    reader.walker.pop();
                    items.push(item?);
                }
                Ok(items)
            },
        )
    }

    fn decode_register(
        &mut self,
        register_type: StructuralTypeId,
    ) -> Result<MachineRegister, String> {
        let (variant, case) = self.read_sum_case(register_type, "MachineRegister")?;
        let indexed = |name: &str| self.read_u8(&case.fields, "index", true, name);
        match variant {
            "X86Rax" => Ok(MachineRegister::X86Rax),
            "X86Rcx" => Ok(MachineRegister::X86Rcx),
            "X86Rdx" => Ok(MachineRegister::X86Rdx),
            "X86Rbx" => Ok(MachineRegister::X86Rbx),
            "X86Rsp" => Ok(MachineRegister::X86Rsp),
            "X86Rbp" => Ok(MachineRegister::X86Rbp),
            "X86Rsi" => Ok(MachineRegister::X86Rsi),
            "X86Rdi" => Ok(MachineRegister::X86Rdi),
            "X86R8" => Ok(MachineRegister::X86R8),
            "X86R9" => Ok(MachineRegister::X86R9),
            "X86R10" => Ok(MachineRegister::X86R10),
            "X86R11" => Ok(MachineRegister::X86R11),
            "X86R12" => Ok(MachineRegister::X86R12),
            "X86R13" => Ok(MachineRegister::X86R13),
            "X86R14" => Ok(MachineRegister::X86R14),
            "X86R15" => Ok(MachineRegister::X86R15),
            "X86Xmm" => Ok(MachineRegister::X86Xmm(indexed("X86Xmm")?)),
            "Aarch64X" => Ok(MachineRegister::Aarch64X(indexed("Aarch64X")?)),
            "Aarch64V" => Ok(MachineRegister::Aarch64V(indexed("Aarch64V")?)),
            "Alpha" => Ok(MachineRegister::Alpha(indexed("Alpha")?)),
            "RiscvX" => match indexed("RiscvX")? {
                number @ 0..=31 => Ok(MachineRegister::RiscvX(number)),
                _ => Err("RISC-V register index must be in 0..32".into()),
            },
            "RiscvF" => match indexed("RiscvF")? {
                number @ 0..=31 => Ok(MachineRegister::RiscvF(number)),
                _ => Err("RISC-V float register index must be in 0..32".into()),
            },
            other => Err(format!(
                "MachineRegister case `{other}` is outside the compiler-owned vocabulary"
            )),
        }
    }

    fn decode_register_set(&mut self, set_type: StructuralTypeId) -> Result<RegisterSet, String> {
        let fields = record_fields(self.program, set_type, "RegisterSet")?;
        let count = self.read_uint(fields, "register_count", false, "register_count")?;
        let registers = self.read_counted_array(
            fields,
            "registers",
            count,
            REGISTER_CAPACITY,
            None,
            "RegisterSet.registers",
            |reader, elem_type| reader.decode_register(elem_type),
        )?;
        Ok(RegisterSet::new(registers))
    }

    fn decode_eightbyte_class(
        &mut self,
        class_type: StructuralTypeId,
    ) -> Result<SystemVEightbyteClass, String> {
        let (variant, _) = self.read_sum_case(class_type, "SystemVEightbyteClass")?;
        match variant {
            "Integer" => Ok(SystemVEightbyteClass::Integer),
            "Sse" => Ok(SystemVEightbyteClass::Sse),
            other => Err(format!(
                "SystemVEightbyteClass case `{other}` is outside the compiler-owned vocabulary"
            )),
        }
    }

    fn decode_value_shape(&mut self, shape_type: StructuralTypeId) -> Result<ValueShape, String> {
        let fields = record_fields(self.program, shape_type, "AbiValueShape")?;
        let class = self.in_field(
            fields,
            "class",
            None,
            "AbiValueShape.class",
            |reader, ty| {
                let (variant, case) = reader.read_sum_case(ty, "AbiValueClass")?;
                match variant {
                    "Integer" => Ok(ValueClass::Integer),
                    "IntegerAggregate" => Ok(ValueClass::IntegerAggregate),
                    "Float" => Ok(ValueClass::Float),
                    "HomogeneousFloatAggregate" => Ok(ValueClass::HomogeneousFloatAggregate {
                        members: reader.read_u8(
                            &case.fields,
                            "members",
                            true,
                            "HomogeneousFloatAggregate.members",
                        )?,
                    }),
                    "SystemVAggregate" => {
                        let first = reader.in_field(
                            &case.fields,
                            "first",
                            Some(case.id),
                            "SystemVAggregate.first",
                            |r, t| r.decode_eightbyte_class(t),
                        )?;
                        let second = reader.in_field(
                            &case.fields,
                            "second",
                            Some(case.id),
                            "SystemVAggregate.second",
                            |r, t| r.decode_eightbyte_class(t),
                        )?;
                        Ok(ValueClass::SystemVAggregate { first, second })
                    }
                    other => Err(format!(
                        "AbiValueClass case `{other}` is outside the compiler-owned vocabulary"
                    )),
                }
            },
        )?;
        Ok(ValueShape {
            class,
            byte_size: self.read_u32(fields, "byte_size", false, "byte_size")?,
            alignment: self.read_u16(fields, "alignment", false, "alignment")?,
        })
    }

    fn decode_indirect_pointer(
        &mut self,
        ptr_type: StructuralTypeId,
    ) -> Result<IndirectPointerLocation, String> {
        let (variant, case) = self.read_sum_case(ptr_type, "IndirectPointerLocation")?;
        match variant {
            "Register" => Ok(IndirectPointerLocation::Register(self.in_field(
                &case.fields,
                "register",
                Some(case.id),
                "indirect register pointer",
                |r, t| r.decode_register(t),
            )?)),
            "Stack" => Ok(IndirectPointerLocation::Stack {
                stack_byte_offset: self.read_u32(
                    &case.fields,
                    "stack_byte_offset",
                    true,
                    "indirect stack pointer",
                )?,
                alignment: self.read_u16(
                    &case.fields,
                    "alignment",
                    true,
                    "indirect stack pointer",
                )?,
            }),
            other => Err(format!(
                "IndirectPointerLocation case `{other}` is outside the compiler-owned vocabulary"
            )),
        }
    }

    fn decode_value_location(
        &mut self,
        loc_type: StructuralTypeId,
    ) -> Result<ValueLocation, String> {
        let (variant, case) = self.read_sum_case(loc_type, "ValueLocation")?;
        match variant {
            "Register" => Ok(ValueLocation::Register {
                register: self.in_field(
                    &case.fields,
                    "register",
                    Some(case.id),
                    "Register location",
                    |r, t| r.decode_register(t),
                )?,
                value_byte_offset: self.read_u32(
                    &case.fields,
                    "value_byte_offset",
                    true,
                    "Register location",
                )?,
                byte_size: self.read_u32(&case.fields, "byte_size", true, "Register location")?,
            }),
            "Stack" => Ok(ValueLocation::Stack {
                stack_byte_offset: self.read_u32(
                    &case.fields,
                    "stack_byte_offset",
                    true,
                    "Stack location",
                )?,
                value_byte_offset: self.read_u32(
                    &case.fields,
                    "value_byte_offset",
                    true,
                    "Stack location",
                )?,
                byte_size: self.read_u32(&case.fields, "byte_size", true, "Stack location")?,
                alignment: self.read_u16(&case.fields, "alignment", true, "Stack location")?,
            }),
            "Indirect" => {
                let has_copy =
                    self.read_bool(&case.fields, "has_copy", true, "Indirect location")?;
                let pointer = self.in_field(
                    &case.fields,
                    "pointer",
                    Some(case.id),
                    "Indirect location",
                    |r, t| r.decode_indirect_pointer(t),
                )?;
                let copy_stack_byte_offset = has_copy
                    .then(|| {
                        self.read_u32(
                            &case.fields,
                            "copy_stack_byte_offset",
                            true,
                            "Indirect location",
                        )
                    })
                    .transpose()?;
                Ok(ValueLocation::Indirect {
                    pointer,
                    copy_stack_byte_offset,
                    byte_size: self.read_u32(
                        &case.fields,
                        "byte_size",
                        true,
                        "Indirect location",
                    )?,
                    alignment: self.read_u16(
                        &case.fields,
                        "alignment",
                        true,
                        "Indirect location",
                    )?,
                })
            }
            other => Err(format!(
                "ValueLocation case `{other}` is outside the compiler-owned vocabulary"
            )),
        }
    }

    fn decode_value_placement(
        &mut self,
        placement_type: StructuralTypeId,
    ) -> Result<ValuePlacement, String> {
        let fields = record_fields(self.program, placement_type, "ValuePlacement")?;
        let shape = self.in_field(fields, "shape", None, "ValuePlacement.shape", |r, t| {
            r.decode_value_shape(t)
        })?;
        let count = self.read_uint(fields, "location_count", false, "location_count")?;
        let locations = self.read_counted_array(
            fields,
            "locations",
            count,
            LOCATION_CAPACITY,
            None,
            "ValuePlacement.locations",
            |r, t| r.decode_value_location(t),
        )?;
        Ok(ValuePlacement { shape, locations })
    }

    fn decode_native_place(&mut self, place_type: StructuralTypeId) -> Result<NativePlace, String> {
        let (variant, case) = self.read_sum_case(place_type, "NativePlace")?;
        let param_id = self.read_uint(&case.fields, "parameter", true, "NativePlace.parameter")?;
        let parameter = NativeParameterId::new(param_id)
            .ok_or_else(|| "NativePlace.parameter must be a nonzero nominal identity".to_owned())?;
        match variant {
            "Parameter" => Ok(NativePlace::Parameter(parameter)),
            "Field" => {
                let layout_id =
                    self.read_uint(&case.fields, "layout", true, "NativePlace::Field.layout")?;
                let count = self.read_uint(
                    &case.fields,
                    "field_path_count",
                    true,
                    "NativePlace::Field.field_path_count",
                )?;
                let field_path = self.read_counted_array(
                    &case.fields,
                    "field_path",
                    count,
                    CALLBACK_FIELD_PATH_CAPACITY,
                    Some(case.id),
                    "NativePlace::Field.field_path",
                    |reader, elem_type| {
                        let declaration: &StructuralTypeDeclaration = reader
                            .program
                            .structural_type(elem_type)
                            .ok_or("NativePlace::Field.field_path element missing")?;
                        let StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape else {
                            return Err("NativePlace::Field.field_path slot is not scalar".into());
                        };
                        let observed = reader
                            .walker
                            .observe_primitive_scalar(declaration, scalar)
                            .ok_or("NativePlace::Field.field_path direct scalar unavailable")?
                            .map_err(|error| {
                                format!("NativePlace::Field.field_path slot: {error:?}")
                            })?;
                        let TerminalStorageContents::Scalar { value, .. } = observed else {
                            return Err("NativePlace::Field.field_path slot is not scalar".into());
                        };
                        let identity =
                            reader.scalar_to_u64(value, "NativePlace::Field.field_path slot")?;
                        LayoutSlotId::new(identity).ok_or_else(|| {
                            "NativePlace::Field.field_path contains a zero slot identity".to_owned()
                        })
                    },
                )?;
                if field_path.is_empty() {
                    return Err("NativePlace::Field.field_path cannot be empty".to_owned());
                }
                Ok(NativePlace::Field {
                    parameter,
                    layout: LayoutPlanId::new(layout_id).ok_or_else(|| {
                        "NativePlace::Field.layout must be a nonzero nominal identity".to_owned()
                    })?,
                    field_path,
                })
            }
            other => Err(format!(
                "NativePlace case `{other}` is outside the compiler-owned vocabulary"
            )),
        }
    }

    fn decode_callback_materialization(
        &mut self,
        mat_type: StructuralTypeId,
    ) -> Result<CallbackMaterialization, String> {
        let fields = record_fields(self.program, mat_type, "CallbackMaterialization")?;
        let binder = self.read_uint(fields, "binder", false, "CallbackMaterialization.binder")?;
        let destination = self.in_field(
            fields,
            "destination",
            None,
            "CallbackMaterialization.destination",
            |r, t| r.decode_native_place(t),
        )?;
        Ok(CallbackMaterialization {
            binder: StaticMachineBinderId::new(binder).ok_or_else(|| {
                "CallbackMaterialization.binder must be a nonzero compiler-issued identity"
                    .to_owned()
            })?,
            destination,
        })
    }

    fn decode_entry_control(
        &mut self,
        ctrl_type: StructuralTypeId,
    ) -> Result<EntryControl, String> {
        let (variant, case) = self.read_sum_case(ctrl_type, "EntryControl")?;
        match variant {
            "CallReturn" => Ok(EntryControl::CallReturn),
            "SupervisorCall" => Ok(EntryControl::SupervisorCall {
                number_register: self.in_field(
                    &case.fields,
                    "number_register",
                    Some(case.id),
                    "SupervisorCall",
                    |r, t| r.decode_register(t),
                )?,
                immediate: self.read_u16(&case.fields, "immediate", true, "SupervisorCall")?,
            }),
            "InterruptReturn" => Ok(EntryControl::InterruptReturn),
            other => Err(format!(
                "EntryControl case `{other}` is outside the compiler-owned vocabulary"
            )),
        }
    }

    fn decode_call_plan(
        &mut self,
        call_type: StructuralTypeId,
        target: target::NativeTarget,
    ) -> Result<CallPlan, String> {
        let fields = record_fields(self.program, call_type, "CallPlan")?;
        let parameter_count =
            self.read_uint(fields, "parameter_count", false, "parameter_count")?;
        let parameters = self.read_counted_array(
            fields,
            "parameters",
            parameter_count,
            PARAMETER_CAPACITY,
            None,
            "CallPlan.parameters",
            |r, t| r.decode_value_placement(t),
        )?;
        let has_result = self.read_bool(fields, "has_result", false, "has_result")?;
        let result = if has_result {
            Some(
                self.in_field(fields, "result", None, "CallPlan.result", |r, t| {
                    r.decode_value_placement(t)
                })?,
            )
        } else {
            None
        };
        let cb_count = self.read_uint(
            fields,
            "callback_materialization_count",
            false,
            "callback_materialization_count",
        )?;
        let callback_materializations = self.read_counted_array(
            fields,
            "callback_materializations",
            cb_count,
            CALLBACK_MATERIALIZATION_CAPACITY,
            None,
            "CallPlan.callback_materializations",
            |r, t| r.decode_callback_materialization(t),
        )?;
        let entry_control = self.in_field(
            fields,
            "entry_control",
            None,
            "CallPlan.entry_control",
            |r, t| r.decode_entry_control(t),
        )?;
        let policy = match entry_control {
            EntryControl::SupervisorCall { immediate: 0, .. } => {
                CallingPolicy::native_syscall_for_target(target)
                    .unwrap_or_else(|| CallingPolicy::native_for_target(target))
            }
            EntryControl::SupervisorCall { .. }
            | EntryControl::CallReturn
            | EntryControl::InterruptReturn => CallingPolicy::native_for_target(target),
        };
        let ordinary_clobbers = self.in_field(
            fields,
            "ordinary_clobbers",
            None,
            "CallPlan.ordinary_clobbers",
            |r, t| r.decode_register_set(t),
        )?;
        Ok(CallPlan {
            policy,
            parameters,
            result,
            callback_materializations,
            ordinary_clobbers,
            stack_alignment: self.read_u16(fields, "stack_alignment", false, "stack_alignment")?,
            shadow_bytes: self.read_u16(fields, "shadow_bytes", false, "shadow_bytes")?,
            entry_control,
        })
    }

    fn decode_machine_regime(
        &mut self,
        regime_type: StructuralTypeId,
    ) -> Result<MachineRegime, String> {
        let (variant, case) = self.read_sum_case(regime_type, "MachineRegime")?;
        match variant {
            "X86Long64" => Ok(MachineRegime::X86Long64),
            "Aarch64A64" => Ok(MachineRegime::Aarch64A64 {
                exception_level: self.read_u8(
                    &case.fields,
                    "exception_level",
                    true,
                    "Aarch64A64",
                )?,
            }),
            "Wasm32Linear" => Ok(MachineRegime::Wasm32Linear),
            "Wasm64Linear" => Ok(MachineRegime::Wasm64Linear),
            "Alpha" => Ok(MachineRegime::Alpha),
            "Riscv64" => Ok(MachineRegime::Riscv64),
            other => Err(format!(
                "MachineRegime case `{other}` is outside the compiler-owned vocabulary"
            )),
        }
    }

    fn decode_machine_state_set(
        &mut self,
        set_type: StructuralTypeId,
    ) -> Result<MachineStateSet, String> {
        let fields = record_fields(self.program, set_type, "MachineStateSet")?;
        const CANDIDATES: [(&str, MachineState); 9] = [
            ("general_registers", MachineState::GeneralRegisters),
            ("vector_registers", MachineState::VectorRegisters),
            ("flags", MachineState::Flags),
            ("instruction_pointer", MachineState::InstructionPointer),
            ("stack_pointer", MachineState::StackPointer),
            ("segment_state", MachineState::SegmentState),
            ("control_state", MachineState::ControlState),
            ("debug_state", MachineState::DebugState),
            ("extended_state", MachineState::ExtendedState),
        ];
        let mut states = MachineStateSet::empty();
        for (name, state) in CANDIDATES {
            if self.read_bool(fields, name, false, name)? {
                states = states.union(MachineStateSet::new([state]));
            }
        }
        Ok(states)
    }

    fn decode_entry_stack(&mut self, stack_type: StructuralTypeId) -> Result<EntryStack, String> {
        let (variant, case) = self.read_sum_case(stack_type, "EntryStack")?;
        match variant {
            "Interrupted" => Ok(EntryStack::Interrupted),
            "Dedicated" => Ok(EntryStack::Dedicated {
                class: self.read_u16(&case.fields, "class", true, "Dedicated")?,
            }),
            "ProviderSelected" => Ok(EntryStack::ProviderSelected),
            other => Err(format!(
                "EntryStack case `{other}` is outside the compiler-owned vocabulary"
            )),
        }
    }

    fn decode_preemption(&mut self, pre_type: StructuralTypeId) -> Result<Preemption, String> {
        let (variant, case) = self.read_sum_case(pre_type, "Preemption")?;
        match variant {
            "NotApplicable" => Ok(Preemption::NotApplicable),
            "Masked" => Ok(Preemption::Masked),
            "Nestable" => Ok(Preemption::Nestable {
                maximum_depth: self.read_u16(&case.fields, "maximum_depth", true, "Nestable")?,
            }),
            "ProviderDefined" => Ok(Preemption::ProviderDefined),
            other => Err(format!(
                "Preemption case `{other}` is outside the compiler-owned vocabulary"
            )),
        }
    }

    fn decode_state_plan(&mut self, state_type: StructuralTypeId) -> Result<StatePlan, String> {
        let fields = record_fields(self.program, state_type, "StatePlan")?;
        Ok(StatePlan {
            initial_regime: self.in_field(
                fields,
                "initial_regime",
                None,
                "StatePlan.initial_regime",
                |r, t| r.decode_machine_regime(t),
            )?,
            interrupted_state: self.in_field(
                fields,
                "interrupted_state",
                None,
                "StatePlan.interrupted_state",
                |r, t| r.decode_machine_state_set(t),
            )?,
            saved_state: self.in_field(
                fields,
                "saved_state",
                None,
                "StatePlan.saved_state",
                |r, t| r.decode_machine_state_set(t),
            )?,
            restored_state: self.in_field(
                fields,
                "restored_state",
                None,
                "StatePlan.restored_state",
                |r, t| r.decode_machine_state_set(t),
            )?,
            permitted_transitive_use: self.in_field(
                fields,
                "permitted_transitive_use",
                None,
                "StatePlan.permitted_transitive_use",
                |r, t| r.decode_machine_state_set(t),
            )?,
            stack: self.in_field(fields, "stack", None, "StatePlan.stack", |r, t| {
                r.decode_entry_stack(t)
            })?,
            preemption: self.in_field(
                fields,
                "preemption",
                None,
                "StatePlan.preemption",
                |r, t| r.decode_preemption(t),
            )?,
        })
    }
}

/// Decodes an `Accepted` `BoundaryPlanResult` directly from `instance`'s result
/// storage cursor, reading only active `0..count` prefixes of fixed-capacity
/// arrays and returning `(result, dispatch, retained_cells, retained_bytes)`.
///
/// Returns `Ok(None)` when `direct_walker` is unavailable or the result is
/// `Rejected` (which carries a byte-sequence message), so the caller falls back
/// to full `BuildTimeValue` projection.
pub(in super::super) fn decode_direct_accepted_plan(
    instance: &TerminalInstance<'_, '_>,
    result_type: StructuralTypeId,
    target: target::NativeTarget,
) -> Result<Option<(BoundaryPlanResult, Option<NativeParameterId>, u64, u64)>, String> {
    let program = instance.program();
    let owner = program.closed_types().map_err(|error| {
        format!("Terminal value requires its published closed type owner: {error:?}")
    })?;
    let cursor = instance
        .observation_cursor(TerminalObservationRoot::Result)
        .map_err(|error| format!("Terminal result contents: {error:?}"))?;
    let Some(walker) = cursor.direct_walker(result_type) else {
        return Ok(None);
    };
    let mut reader = DirectReader {
        program,
        owner,
        walker,
    };
    let (variant, accepted_case) = reader.read_sum_case(result_type, "BoundaryPlanResult")?;
    if variant != "Accepted" {
        return Ok(None);
    }
    let plan_field = find_field(program, &accepted_case.fields, "plan", "Accepted")?;
    let plan_type = structural_field_type(plan_field, "Accepted.plan")?;
    let Some(plan_cells) = max_retained_cells(program, plan_type, 32) else {
        return Ok(None);
    };
    let total_cells = plan_cells
        .checked_add(1)
        .ok_or("calling policy result cell count overflowed")?;
    let (plan, dispatch) = reader.in_field(
        &accepted_case.fields,
        "plan",
        Some(accepted_case.id),
        "Accepted.plan",
        |reader, plan_type| {
            let fields = record_fields(reader.program, plan_type, "BoundaryEntryPlan")?;
            let dispatch = reader.in_field(
                fields,
                "table_arguments",
                None,
                "BoundaryEntryPlan.table_arguments",
                |reader, table_type| {
                    let (role, argument_case) =
                        reader.read_sum_case(table_type, "TableArguments")?;
                    match role {
                        "PassAll" => Ok(None),
                        "DispatchOnly" => {
                            let parameter = reader.read_uint(
                                &argument_case.fields,
                                "parameter",
                                true,
                                "dispatch parameter",
                            )?;
                            Ok(Some(NativeParameterId::new(parameter).ok_or(
                                "DispatchOnly requires a nonzero native parameter identity",
                            )?))
                        }
                        other => Err(format!("unknown table argument role `{other}`")),
                    }
                },
            )?;
            let call =
                reader.in_field(fields, "call", None, "BoundaryEntryPlan.call", |r, t| {
                    r.decode_call_plan(t, target)
                })?;
            let state =
                reader.in_field(fields, "state", None, "BoundaryEntryPlan.state", |r, t| {
                    r.decode_state_plan(t)
                })?;
            Ok((
                BoundaryPlanResult::Accepted(BoundaryEntryPlan { call, state }),
                dispatch,
            ))
        },
    )?;
    Ok(Some((plan, dispatch, total_cells, 0)))
}
