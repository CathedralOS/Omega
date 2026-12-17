//! Read settings from the returned BuildPlan. The admitted receiver supplies
//! the declaration. Both execution paths retain argument zero after return.
//! A source-backed entry also supplies its expected fields and type labels.
//! Product selection and host facets have separate admission rules.

use build_model::values::BuildTimeValue;
use package_compilation::build_execution::build_value::extract_build_settings;
use package_compilation::normalized_build_settings::EvaluatedBuildSettings;
use package_compilation::optimization_requests::OptimizationReportRequest;
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, IntegerValue, StructuralTypeId};
use terminal_interpreter::{
    TerminalInstance, TerminalScalarValue, TerminalStorageContents, TerminalStorageObservationValue,
};
use terminal_psi::{StructuralFieldDeclaration, StructuralFieldType, StructuralTypeShape};

pub(crate) fn extract(
    instance: &TerminalInstance<'_, '_>,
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
    for field in fields {
        let name = label(instance, field.identity)?;
        if !is_setting(name) {
            continue;
        }
        if values.iter().any(|(key, _)| key == name) {
            return Err(format!("Build backing has ambiguous `{name}` fields"));
        }
        let template = templates.and_then(|rows| rows.iter().find(|(key, _)| key == name));
        path.clear();
        path.push(Path::Field(field.id));
        let value = read_field(instance, &mut path, field, template.map(|(_, value)| value))?;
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
    path: &mut Vec<Path>,
    field: &StructuralFieldDeclaration,
    template: Option<&BuildTimeValue>,
) -> Result<BuildTimeValue, String> {
    if field.relevance.is_erased() {
        return Err("Build settings cannot copy an erased field".to_owned());
    }
    if let StructuralFieldType::Structural(structural_type) = field.field_type {
        return read_structural(instance, path, structural_type, template);
    }
    read_leaf(instance, path)
}

// declare_data_record qualifies the declaration name with its resolved
// owner. Storage lookup still uses the full structural ID. BuildTimeValue
// carries the source spelling, as in the source-backed initial value.
// Only a closed record has a bare owner suffix. Preserve applications.
fn record_name(identity: &str) -> &str {
    match identity.rsplit_once('@') {
        Some((name, owner))
            if owner
                .parse::<std::num::NonZeroU32>()
                .is_ok_and(|id| id.to_string() == owner) =>
        {
            name
        }
        _ => identity,
    }
}

fn read_structural(
    instance: &TerminalInstance<'_, '_>,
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
                _ => (record_name(label(instance, declaration.identity)?), &[][..]),
            };
            Ok(BuildTimeValue::Struct {
                type_name: type_name.to_owned(),
                fields: read_fields(instance, path, fields, templates)?,
            })
        }
        StructuralTypeShape::Sum { cases } => {
            let observed = instance
                .observe_storage(
                    terminal_interpreter::TerminalObservationRoot::ReturnedArgument(0),
                    path,
                )
                .map_err(|error| format!("Build case readback: {error:?}"))?;
            let TerminalStorageObservationValue::Storage(TerminalStorageContents::Case(selected)) =
                observed
            else {
                return Err("Build sum readback did not retain its selected case".to_owned());
            };
            let case = cases
                .iter()
                .find(|case| case.id == selected)
                .ok_or_else(|| "Build result variant is not part of its declared type".to_owned())?;
            path.push(Path::Case(selected));
            let payload = read_fields(instance, path, &case.fields, &[]);
            path.pop();
            Ok(BuildTimeValue::Case {
                variant: label(instance, case.identity)?.to_owned(),
                payload: payload?,
            })
        }
        StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::ByteSequence(_) => {
            read_leaf(instance, path)
        }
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
                let element = read_structural(instance, path, *element, template);
                path.pop();
                elements.push(element?);
            }
            Ok(BuildTimeValue::Array(elements))
        }
        _ => Err(
            "Build setting must be a plain value; references and host facets cannot be exported as settings"
                .to_owned(),
        ),
    }
}

fn read_fields(
    instance: &TerminalInstance<'_, '_>,
    path: &mut Vec<Path>,
    fields: &[StructuralFieldDeclaration],
    templates: &[(String, BuildTimeValue)],
) -> Result<Vec<(String, BuildTimeValue)>, String> {
    let mut values = Vec::with_capacity(fields.len());
    for field in fields {
        let name = label(instance, field.identity)?;
        let template = templates
            .iter()
            .find(|(candidate, _)| candidate == name)
            .map(|(_, value)| value);
        path.push(Path::Field(field.id));
        let value = read_field(instance, path, field, template);
        path.pop();
        values.push((name.to_owned(), value?));
    }
    Ok(values)
}

fn read_leaf(instance: &TerminalInstance<'_, '_>, path: &[Path]) -> Result<BuildTimeValue, String> {
    let observed = instance
        .observe_storage(
            terminal_interpreter::TerminalObservationRoot::ReturnedArgument(0),
            path,
        )
        .map_err(|error| format!("Build field readback: {error:?}"))?;
    match observed {
        TerminalStorageObservationValue::Bytes(bytes) => {
            let mut copied = vec![0; bytes.len()];
            bytes
                .copy_to(&mut copied)
                .map_err(|error| format!("Build byte readback: {error:?}"))?;
            Ok(BuildTimeValue::Text(copied))
        }
        TerminalStorageObservationValue::Storage(TerminalStorageContents::Scalar {
            value: TerminalScalarValue::Boolean(value),
            ..
        }) => Ok(BuildTimeValue::Bool(value)),
        TerminalStorageObservationValue::Storage(TerminalStorageContents::Scalar {
            value: TerminalScalarValue::Integer { value, .. },
            ..
        }) => {
            let integer = match value {
                IntegerValue::Signed(value) => i64::try_from(value),
                IntegerValue::Unsigned(value) => i64::try_from(value),
            }
            .map_err(|_| "Build setting integer exceeds the result representation".to_owned())?;
            Ok(BuildTimeValue::Int(integer))
        }
        _ => Err("Build setting has no supported scalar result representation".to_owned()),
    }
}
