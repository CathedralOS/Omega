// Reads normalized `EvaluatedBuildSettings` and `OptimizationReportRequest` out
// of the `BuildPlan` retained in argument zero after a `Build` machine returns.
//
// We inspect the admitted structural type declaration for argument zero, select
// only the eight recognized setting fields (`subsystem`, `identifier`,
// `optimizations`, `x86_deployment_features`, `cpu_features`,
// `elf_interpreter`, `tests`, `proof`), and decode each field into a
// `BuildTimeValue` tree before delegating validation to `extract_build_settings`.
// When the interpreter provides a direct `TerminalStorageWalker` for the root
// structural type, we read scalars and sum tags through the walker and fall
// back to path-based cursor observation for byte sequences or when no direct
// walker is available.

// Scope boundary: product selection and host facets follow separate admission
// rules and are skipped at the top level, while erased fields, references, and
// host facets inside a setting field are refused. When a source-backed `initial`
// template is supplied, every expected setting field must be present; minimal
// invocation receivers with no setting fields fall back to defaults only when
// no template was supplied, never replacing a partial settings record.

use build_model::values::BuildTimeValue;
use package_compilation::build_execution::build_value::extract_build_settings;
use package_compilation::normalized_build_settings::EvaluatedBuildSettings;
use package_compilation::optimization_requests::OptimizationReportRequest;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, IntegerValue, StructuralCaseId, StructuralTypeId,
};
use terminal_interpreter::{
    TerminalInstance, TerminalObservationRoot, TerminalScalarValue, TerminalStorageContents,
    TerminalStorageCursor, TerminalStorageObservationValue, TerminalStorageWalker,
};
use terminal_psi::{StructuralFieldDeclaration, StructuralFieldType, StructuralTypeShape};

pub(crate) fn extract(
    instance: &TerminalInstance<'_, '_>,
    record_names: &RecordNames,
    parameter: &terminal_psi::StructuralParameterDeclaration,
    initial: Option<&BuildTimeValue>,
) -> Result<(EvaluatedBuildSettings, OptimizationReportRequest), String> {
    let templates = match initial {
        Some(BuildTimeValue::Struct { fields, .. }) => Some(fields.as_slice()),
        Some(_) => return Err("Build input must be a record".to_owned()),
        None => None,
    };
    let declaration = instance
        .program()
        .structural_type(parameter.structural_type)
        .ok_or_else(|| "Build entry lost its structural declaration".to_owned())?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Err("Build entry backing is not a record".to_owned());
    };
    let mut values = Vec::with_capacity(8);
    let mut path = Vec::with_capacity(4);
    let mut observation: Option<(
        TerminalStorageCursor<'_, '_>,
        Option<TerminalStorageWalker<'_, '_>>,
    )> = None;
    for field in fields {
        let name = label(instance, field.identity)?;
        if !is_setting(name) {
            continue;
        }
        if values.iter().any(|(key, _)| key == name) {
            return Err(format!("Build backing has ambiguous `{name}` fields"));
        }
        let template = templates.and_then(|rows| rows.iter().find(|(key, _)| key == name));
        let (cursor, walker) = match &mut observation {
            Some(pair) => pair,
            None => {
                let cursor = instance
                    .observation_cursor(TerminalObservationRoot::ReturnedArgument(0))
                    .map_err(|error| format!("Build field readback: {error:?}"))?;
                let walker = cursor.direct_walker(parameter.structural_type);
                observation.insert((cursor, walker))
            }
        };
        path.clear();
        path.push(Path::Field(field.id));
        let value = read_field(
            instance,
            record_names,
            cursor,
            walker.as_mut(),
            fields,
            field,
            &mut path,
            template.map(|(_, value)| value),
            None,
        )?;
        values.push((name.to_owned(), value));
    }
    if let Some(expected) = templates {
        for (name, _) in expected {
            if is_setting(name) && !values.iter().any(|(key, _)| key == name) {
                return Err(format!("Build record has no `{name}` field"));
            }
        }
    } else if values.is_empty() {
        // Minimal invocation receivers can carry just the Product and
        // directory facets. Never replace a partial settings record.
        return Ok((Default::default(), Default::default()));
    }
    extract_build_settings(&BuildTimeValue::Struct {
        type_name: package_compilation::build_declarations::BUILD_TYPE_NAME.to_owned(),
        fields: values,
    })
}

fn is_setting(name: &str) -> bool {
    matches!(
        name,
        "subsystem"
            | "identifier"
            | "optimizations"
            | "x86_deployment_features"
            | "cpu_features"
            | "elf_interpreter"
            | "tests"
            | "proof"
    )
}

fn label<'instance>(
    instance: &'instance TerminalInstance<'_, '_>,
    identity: terminal_psi::TerminalIdentityIndex,
) -> Result<&'instance str, String> {
    instance
        .program()
        .module()
        .identities
        .text(identity)
        .ok_or_else(|| "Build result declaration has no descriptor label".to_owned())
}

fn read_field(
    instance: &TerminalInstance<'_, '_>,
    record_names: &RecordNames,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    fields: &[StructuralFieldDeclaration],
    field: &StructuralFieldDeclaration,
    path: &mut Vec<Path>,
    template: Option<&BuildTimeValue>,
    payload_case: Option<StructuralCaseId>,
) -> Result<BuildTimeValue, String> {
    if field.relevance.is_erased() {
        return Err("Build settings cannot copy an erased field".to_owned());
    }
    if let StructuralFieldType::Structural(structural_type) = field.field_type {
        if let Some(walker) = walker.as_deref_mut() {
            if let Some(case) = payload_case {
                walker.push_case(case);
            }
            walker.push_field(field.identity);
        }
        let result = read_structural(
            instance,
            record_names,
            cursor,
            walker.as_deref_mut(),
            path,
            structural_type,
            template,
        );
        if let Some(walker) = walker {
            walker.pop();
            if payload_case.is_some() {
                walker.pop();
            }
        }
        return result;
    }
    if field.field_type.scalar_type().is_some()
        && let Some(walker) = walker.as_deref()
    {
        let contents = walker
            .observe_scalar_field(fields, field, payload_case.is_some())
            .map_err(|error| format!("Build field readback: {error:?}"))?;
        return decode_scalar_contents(contents);
    }
    read_leaf(cursor, path)
}

// Sorted by `StructuralTypeId` so record name fallback can binary-search in `read_structural`.
type RecordNames = [(StructuralTypeId, String)];

fn read_structural(
    instance: &TerminalInstance<'_, '_>,
    record_names: &RecordNames,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    path: &mut Vec<Path>,
    structural_type: StructuralTypeId,
    template: Option<&BuildTimeValue>,
) -> Result<BuildTimeValue, String> {
    let declaration = instance
        .program()
        .structural_type(structural_type)
        .ok_or_else(|| "Build result lost its structural declaration".to_owned())?;
    match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => {
            let (type_name, templates) = match template {
                Some(BuildTimeValue::Struct { type_name, fields }) => {
                    (type_name.as_str(), fields.as_slice())
                }
                _ => (match record_names.binary_search_by_key(&structural_type,|row|row.0){
Ok(index)=>record_names[index].1.as_str(),
Err(_)=>label(instance,declaration.identity)?,
},&[][..]),
            };
            Ok(BuildTimeValue::Struct {
                type_name: type_name.to_owned(),
                fields: read_fields(instance,record_names, cursor, walker, path, fields, templates, None)?,
            })
        }
        StructuralTypeShape::Sum { cases } => {
            let selected = if let Some(walker) = walker.as_deref() {
                walker
                    .observe_sum_case(structural_type)
                    .map_err(|error| format!("Build case readback: {error:?}"))?
            } else {
                let observed = cursor
                    .observe(path)
                    .map_err(|error| format!("Build case readback: {error:?}"))?;
                let TerminalStorageObservationValue::Storage(TerminalStorageContents::Case(
                    selected,
                )) = observed
                else {
                    return Err("Build sum readback did not retain its selected case".to_owned());
                };
                selected
            };
            let case = cases
                .iter()
                .find(|case| case.id == selected)
                .ok_or_else(|| "Build result variant is not part of its declared type".to_owned())?;
            path.push(Path::Case(selected));
            let payload = read_fields(
                instance,
                record_names,
                cursor,
                walker,
                path,
                &case.fields,
                &[],
                Some(selected),
            );
            path.pop();
            Ok(BuildTimeValue::Case {
                variant: label(instance, case.identity)?.to_owned(),
                payload: payload?,
            })
        }
        StructuralTypeShape::PrimitiveScalar(scalar) => {
            if let Some(walker) = walker.as_deref()
                && let Some(observed) = walker.observe_primitive_scalar(declaration, *scalar)
            {
                let contents =
                    observed.map_err(|error| format!("Build field readback: {error:?}"))?;
                return decode_scalar_contents(contents);
            }
            read_leaf(cursor, path)
        }
        StructuralTypeShape::ByteSequence(_) => read_leaf(cursor, path),
        StructuralTypeShape::FixedArray { element, length } => {
            let length = length
                .literal()
                .ok_or_else(|| "Build array setting has no literal extent".to_owned())?;
            let templates = match template {
                Some(BuildTimeValue::Array(elements)) => elements.as_slice(),
                _ => &[][..],
            };
            let mut elements = Vec::with_capacity(usize::try_from(length).unwrap_or(0));
            for element_index in 0..length {
                let template = usize::try_from(element_index)
                    .ok()
                    .and_then(|template_index| templates.get(template_index));
                path.push(Path::FixedIndex(element_index));
                if let Some(walker) = walker.as_deref_mut() {
                    walker.push_index(element_index);
                }
                let element = read_structural(
                    instance,
                    record_names,
                    cursor,
                    walker.as_deref_mut(),
                    path,
                    *element,
                    template,
                );
                if let Some(walker) = walker.as_deref_mut() {
                    walker.pop();
                }
                path.pop();
                elements.push(element?);
            }
            Ok(BuildTimeValue::Array(elements))
        }
        StructuralTypeShape::Opaque | StructuralTypeShape::BorrowingOpaque { .. } | StructuralTypeShape::Reference { .. } | StructuralTypeShape::ElementView { .. } | StructuralTypeShape::Mixed { .. } | StructuralTypeShape::TargetSum { .. } | StructuralTypeShape::AtomicCell(_) | StructuralTypeShape::TypeParameter => Err(
            "Build setting must be a plain value; references and host facets cannot be exported as settings"
                .to_owned(),
        ),
    }
}

fn read_fields(
    instance: &TerminalInstance<'_, '_>,
    record_names: &RecordNames,
    cursor: &TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut TerminalStorageWalker<'_, '_>>,
    path: &mut Vec<Path>,
    fields: &[StructuralFieldDeclaration],
    templates: &[(String, BuildTimeValue)],
    payload_case: Option<StructuralCaseId>,
) -> Result<Vec<(String, BuildTimeValue)>, String> {
    let mut values = Vec::with_capacity(fields.len());
    for field in fields {
        let name = label(instance, field.identity)?;
        let template = templates
            .iter()
            .find(|(candidate, _)| candidate == name)
            .map(|(_, value)| value);
        path.push(Path::Field(field.id));
        let value = read_field(
            instance,
            record_names,
            cursor,
            walker.as_deref_mut(),
            fields,
            field,
            path,
            template,
            payload_case,
        );
        path.pop();
        values.push((name.to_owned(), value?));
    }
    Ok(values)
}

fn decode_scalar_contents(contents: TerminalStorageContents) -> Result<BuildTimeValue, String> {
    match contents {
        TerminalStorageContents::Scalar {
            value: TerminalScalarValue::BooleanBits(value, _),
            ..
        } => Ok(BuildTimeValue::Bool(value)),
        TerminalStorageContents::Scalar {
            value: TerminalScalarValue::Integer { value, .. },
            ..
        } => {
            let integer = match value {
                IntegerValue::Signed(value) => i64::try_from(value),
                IntegerValue::Unsigned(value) => i64::try_from(value),
            }
            .map_err(|_| "Build setting integer exceeds the result representation".to_owned())?;
            Ok(BuildTimeValue::Int(integer))
        }
        TerminalStorageContents::Scalar { .. }
        | TerminalStorageContents::Case(_)
        | TerminalStorageContents::Bytes(_)
        | TerminalStorageContents::Elements { .. } => {
            Err("Build setting has no supported scalar result representation".to_owned())
        }
    }
}

fn read_leaf(
    cursor: &TerminalStorageCursor<'_, '_>,
    path: &[Path],
) -> Result<BuildTimeValue, String> {
    let observed = cursor
        .observe(path)
        .map_err(|error| format!("Build field readback: {error:?}"))?;
    match observed {
        TerminalStorageObservationValue::Bytes(bytes) => {
            let mut copied = vec![0; bytes.len()];
            bytes
                .copy_to(&mut copied)
                .map_err(|error| format!("Build byte readback: {error:?}"))?;
            Ok(BuildTimeValue::Text(copied))
        }
        TerminalStorageObservationValue::Storage(contents) => decode_scalar_contents(contents),
        _ => Err("Build setting has no supported scalar result representation".to_owned()),
    }
}
