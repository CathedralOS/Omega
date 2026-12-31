// Projects `BuildTimeValue` arguments into interpreter boundary storage and reads typed results back.
use build_model::values::BuildTimeValue;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, ClosedScalarType, IntegerValue, ScalarType,
    StructuralTypeId,
};
use terminal_interpreter::{
    TerminalBoundaryStorageValue, TerminalInstance, TerminalObservationRoot, TerminalProgram,
    TerminalScalarValue, TerminalStorageContents, TerminalStorageObservationValue,
    TerminalStructuralContents, TerminalStructuralValue,
};
use terminal_psi::{StructuralFieldDeclaration, StructuralFieldType, StructuralTypeShape};

// Runtime widths come from the exact published program. This lookup never
// resolves a binder or closes an independently supplied type at a use site.
fn closed_types<'program>(
    program: &'program TerminalProgram<'_>,
) -> Result<&'program terminal_codec::ClosedTypeCatalog, String> {
    program.closed_types().map_err(|error| {
        format!("Terminal value requires its published closed type owner: {error:?}")
    })
}

pub fn input_contents(
    program: &TerminalProgram<'_>,
    argument_index: u32,
    structural_type: StructuralTypeId,
    value: &BuildTimeValue,
) -> Result<TerminalStructuralContents, String> {
    let owner = closed_types(program)?;
    let mut values = Vec::new();
    write_structural(
        program,
        owner,
        structural_type,
        value,
        &mut Vec::new(),
        &mut values,
    )?;
    if !values.is_sorted_by(|left, right| left.path <= right.path) {
        values.sort_unstable_by(|left, right| left.path.cmp(&right.path));
    }
    Ok(TerminalStructuralContents {
        argument_index,
        values,
    })
}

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

fn write_structural(
    program: &TerminalProgram<'_>,
    owner: &terminal_codec::ClosedTypeCatalog,
    structural_type: StructuralTypeId,
    value: &BuildTimeValue,
    path: &mut Vec<Path>,
    values: &mut Vec<TerminalBoundaryStorageValue>,
) -> Result<(), String> {
    let declaration = program
        .structural_type(structural_type)
        .ok_or_else(|| "Terminal input lost its structural declaration".to_owned())?;
    match (&declaration.shape, value) {
        (StructuralTypeShape::ByteSequence(carrier), BuildTimeValue::Text(bytes))
            if carrier.is_shared_readable_view() =>
        {
            values.push(TerminalBoundaryStorageValue {
                path: path.clone(),
                contents: TerminalStorageContents::Bytes(bytes.as_slice().into()),
            });
            Ok(())
        }
        (
            StructuralTypeShape::Record { fields, .. },
            BuildTimeValue::Struct {
                fields: supplied, ..
            },
        ) => write_fields(program, owner, fields, supplied, path, values),
        (StructuralTypeShape::Sum { cases }, BuildTimeValue::Case { variant, payload }) => {
            let variant = variant.as_ref();
            let mut matching = cases
                .iter()
                .filter(|case| program.module().identities.text(case.identity) == Some(variant));
            let selected = matching
                .next()
                .ok_or_else(|| format!("Terminal input has no `{variant}` case"))?;
            if matching.next().is_some() {
                return Err(format!("Terminal input has ambiguous `{variant}` cases"));
            }
            values.push(TerminalBoundaryStorageValue {
                path: path.clone(),
                contents: TerminalStorageContents::Case(selected.id),
            });
            path.push(Path::Case(selected.id));
            let result = write_fields(program, owner, &selected.fields, payload, path, values);
            path.pop();
            result
        }
        (StructuralTypeShape::FixedArray { element, length }, BuildTimeValue::Array(elements)) => {
            let length = length
                .literal()
                .ok_or("Terminal input array extent is not closed")?;
            if usize::try_from(length).ok() != Some(elements.len()) {
                return Err("Terminal input array differs from its declared extent".into());
            }
            for (ordinal, element_value) in elements.iter().enumerate() {
                path.push(Path::FixedIndex(ordinal as u64));
                let result =
                    write_structural(program, owner, *element, element_value, path, values);
                path.pop();
                result?;
            }
            Ok(())
        }
        (
            StructuralTypeShape::ElementView {
                element,
                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
            },
            BuildTimeValue::Array(elements),
        ) => {
            let mut contents = Vec::with_capacity(elements.len());
            let mut element_path = vec![Path::FixedIndex(0)];
            for (ordinal, value) in elements.iter().enumerate() {
                element_path[0] = Path::FixedIndex(
                    u64::try_from(ordinal)
                        .map_err(|_| "Terminal sequence input exceeds its index namespace")?,
                );
                write_structural(
                    program,
                    owner,
                    *element,
                    value,
                    &mut element_path,
                    &mut contents,
                )?;
            }
            if !contents.is_sorted_by(|left, right| left.path <= right.path) {
                contents.sort_unstable_by(|left, right| left.path.cmp(&right.path));
            }
            values.push(TerminalBoundaryStorageValue {
                path: path.clone(),
                contents: TerminalStorageContents::Elements {
                    length: elements.len(),
                    values: contents.into(),
                },
            });
            Ok(())
        }
        (StructuralTypeShape::PrimitiveScalar(scalar), _) => {
            write_scalar(owner, *scalar, *scalar, value, path, values)
        }
        _ => Err("Terminal input is not a plain value of its exact formal shape".into()),
    }
}

// Below this field count, a linear scan over `supplied` avoids allocating and
// sorting a name-index vector on every small record projection.
const SORTED_FIELD_LOOKUP_THRESHOLD: usize = 4;

fn find_unique_supplied_field<'value>(
    supplied: &'value [(Box<str>, BuildTimeValue)],
    sorted_supplied_by_name: Option<&[(&str, usize)]>,
    field_name: &str,
) -> Result<&'value BuildTimeValue, String> {
    if let Some(sorted_supplied) = sorted_supplied_by_name {
        let lower_bound_index = first_sorted_index_by(sorted_supplied, |(candidate_name, _)| {
            *candidate_name < field_name
        });
        let Some(&(matched_name, supplied_index)) = sorted_supplied.get(lower_bound_index) else {
            return Err(format!("Terminal input is missing `{field_name}`"));
        };
        if matched_name != field_name {
            return Err(format!("Terminal input is missing `{field_name}`"));
        }
        if sorted_supplied
            .get(lower_bound_index + 1)
            .is_some_and(|(next_name, _)| *next_name == field_name)
        {
            return Err(format!("Terminal input repeats `{field_name}`"));
        }
        return Ok(&supplied[supplied_index].1);
    }
    let mut matching = supplied
        .iter()
        .filter(|(candidate_name, _)| candidate_name.as_ref() == field_name);
    let (_, value) = matching
        .next()
        .ok_or_else(|| format!("Terminal input is missing `{field_name}`"))?;
    if matching.next().is_some() {
        return Err(format!("Terminal input repeats `{field_name}`"));
    }
    Ok(value)
}

fn write_fields(
    program: &TerminalProgram<'_>,
    owner: &terminal_codec::ClosedTypeCatalog,
    fields: &[StructuralFieldDeclaration],
    supplied: &[(Box<str>, BuildTimeValue)],
    path: &mut Vec<Path>,
    values: &mut Vec<TerminalBoundaryStorageValue>,
) -> Result<(), String> {
    if fields.len() != supplied.len() {
        return Err("Terminal input differs from its complete field roster".into());
    }
    let sorted_supplied_by_name = if supplied.len() > SORTED_FIELD_LOOKUP_THRESHOLD {
        let mut by_name: Vec<(&str, usize)> = supplied
            .iter()
            .enumerate()
            .map(|(supplied_index, (candidate_name, _))| (candidate_name.as_ref(), supplied_index))
            .collect();
        by_name.sort_unstable_by(|left, right| left.0.cmp(right.0));
        Some(by_name)
    } else {
        None
    };
    for field in fields {
        if field.relevance.is_erased() {
            return Err("Terminal input cannot manufacture erased evidence".into());
        }
        let name = label(program, field.identity)?;
        let value = find_unique_supplied_field(supplied, sorted_supplied_by_name.as_deref(), name)?;
        path.push(Path::Field(field.id));
        let result = match &field.field_type {
            StructuralFieldType::Structural(child) => {
                write_structural(program, owner, *child, value, path, values)
            }
            kind @ (StructuralFieldType::ByteSequence(_)
            | StructuralFieldType::PredicateByteSequence { .. })
                if kind
                    .byte_sequence_carrier()
                    .is_some_and(|carrier| carrier.is_shared_readable_view()) =>
            {
                let BuildTimeValue::Text(bytes) = value else {
                    return Err("Terminal byte field requires actual immutable contents".into());
                };
                if !kind.byte_predicates().holds_for(bytes) {
                    return Err("Terminal byte contents do not satisfy the field predicates".into());
                }
                values.push(TerminalBoundaryStorageValue {
                    path: path.clone(),
                    contents: TerminalStorageContents::Bytes(bytes.as_slice().into()),
                });
                Ok(())
            }
            kind @ (StructuralFieldType::Scalar(_)
            | StructuralFieldType::Atomic(_)
            | StructuralFieldType::AtomicBoundedInteger(_)
            | StructuralFieldType::BoundedInteger(_)
            | StructuralFieldType::RefinedScalar(_)
            | StructuralFieldType::IeeeFloat(_)
            | StructuralFieldType::ByteSequence(_)
            | StructuralFieldType::PredicateByteSequence { .. }
            | StructuralFieldType::Erased { .. }) => {
                let scalar = kind
                    .scalar_type()
                    .ok_or("Terminal input field is not plain scalar storage")?;
                let stored = field
                    .storage
                    .as_ref()
                    .and_then(|storage| storage.stored_scalar())
                    .unwrap_or(scalar);
                write_scalar(owner, scalar, stored, value, path, values)
            }
        };
        path.pop();
        result?;
    }
    Ok(())
}

fn scalar_value(
    owner: &terminal_codec::ClosedTypeCatalog,
    scalar: ScalarType,
    value: &BuildTimeValue,
) -> Result<TerminalScalarValue, String> {
    let closed = owner.scalar(scalar).map_err(|error| {
        format!("Terminal input scalar is not in its published type owner: {error:?}")
    })?;
    Ok(match (scalar, closed, value) {
        (
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            BuildTimeValue::Bool(value),
        ) => TerminalScalarValue::BooleanBits(*value, semantic_vocabulary::BooleanWidth::BYTE),
        (
            ScalarType::IeeeFloat(_),
            ClosedScalarType::IeeeFloat(format),
            BuildTimeValue::Float(value),
        ) if value.format() == format => TerminalScalarValue::IeeeFloat(*value),
        (
            ScalarType::IeeeFloat(_),
            ClosedScalarType::IeeeFloat(format),
            BuildTimeValue::UndeterminedNaN(actual),
        ) if *actual == format => TerminalScalarValue::UndeterminedNaN(format),
        (
            ScalarType::Integer(raw),
            ClosedScalarType::Integer(integer),
            BuildTimeValue::Int(value),
        ) if integer.bits() <= 64 => {
            // Build integers carry full 64-bit unsigned bit patterns inside an `i64`
            // (see `integer_value` on the read side), so unsigned types reinterpret
            // the bits via `as u64` before checking the declared integer range.
            let value = if integer.sign() == semantic_vocabulary::IntegerSign::Signed {
                IntegerValue::Signed(i128::from(*value))
            } else {
                IntegerValue::Unsigned(u128::from(*value as u64))
            };
            if !raw.admits(value) {
                return Err("Terminal input integer exceeds its declared range".into());
            }
            TerminalScalarValue::Integer {
                scalar_type: raw,
                value,
            }
        }
        _ => return Err("Terminal input scalar differs from its declared logical type".into()),
    })
}

/// A returned callable is the exact declaration its descriptor selected,
/// retaining any bound requirement identity. A static application has no
/// plain declaration identity, so it is refused rather than renamed.
fn static_callable(
    program: &TerminalProgram<'_>,
    contract: semantic_vocabulary::CallableContractId,
    descriptor: semantic_vocabulary::MachineDescriptorId,
) -> Result<BuildTimeValue, String> {
    let module = program.module();
    let descriptor = module
        .execution
        .callables
        .descriptor(descriptor)
        .filter(|selected| selected.contract == contract)
        .ok_or("Terminal callable result has no descriptor for its contract")?;
    let requirement = descriptor
        .origin
        .requirement
        .map(|id| label(program, id).map(Box::from))
        .transpose()?;
    let declaration = module
        .machine(descriptor.machine)
        .and_then(|machine| machine.declaration.as_ref())
        .ok_or("Terminal callable result selects a machine without its declaration")?;
    if declaration.specialization.is_some() {
        return Err(
            "Terminal callable result selects a static application; a result keeps only a named machine selection"
                .into(),
        );
    }
    Ok(BuildTimeValue::StaticCallable {
        owner: Box::from(label(program, declaration.machine.identity())?),
        callable: Box::from(label(program, declaration.callable)?),
        requirement,
    })
}

/// Project a checked family record to the uncaptured template selected by every row.
fn read_finite_family_callable(
    program: &TerminalProgram<'_>,
    cursor: &terminal_interpreter::TerminalStorageCursor<'_, '_>,
    fields: &[StructuralFieldDeclaration],
    path: &mut Vec<Path>,
) -> Result<BuildTimeValue, String> {
    let module = program.module();
    let mut selected = None;
    for field in fields {
        if field.relevance.is_erased() {
            continue;
        }
        path.push(Path::Field(field.id));
        let observed = cursor.observe(path);
        path.pop();
        let observed = observed.map_err(|error| {
            format!(
                "Terminal finite-family result field {}: {error:?}",
                label(program, field.identity).unwrap_or("?")
            )
        })?;
        let TerminalStorageObservationValue::Storage(TerminalStorageContents::Scalar {
            value:
                TerminalScalarValue::Callable {
                    contract,
                    descriptor,
                },
            ..
        }) = observed
        else {
            return Err("Terminal finite-family result row is not a callable descriptor".into());
        };
        let descriptor = module
            .execution
            .callables
            .descriptor(descriptor)
            .filter(|row| row.contract == contract)
            .ok_or("Terminal finite-family result row has no descriptor for its contract")?;
        let requirement = descriptor.origin.requirement;
        let declaration = module
            .machine(descriptor.machine)
            .and_then(|machine| machine.declaration.as_ref())
            .ok_or("Terminal finite-family result row selects a machine without its declaration")?;
        let Some(specialization) = declaration.specialization.as_ref() else {
            return Err(
                "Terminal finite-family result row is not a specialized family member".into(),
            );
        };
        if specialization.capture.is_some() {
            return Err(
                "Terminal finite-family result captures outer state and cannot be a constant"
                    .into(),
            );
        }
        let row_identity = (
            specialization.template.identity(),
            specialization.template_callable,
            requirement,
        );
        match selected {
            None => selected = Some(row_identity),
            Some(existing) if existing == row_identity => {}
            Some(_) => {
                return Err(
                    "Terminal finite-family result rows select different template declarations"
                        .into(),
                );
            }
        }
    }
    let Some((owner, callable, requirement)) = selected else {
        return Err("Terminal finite-family result has no rows".into());
    };
    Ok(BuildTimeValue::StaticCallable {
        owner: Box::from(label(program, owner)?),
        callable: Box::from(label(program, callable)?),
        requirement: requirement
            .map(|id| label(program, id).map(Box::from))
            .transpose()?,
    })
}

/// Convert a returned scalar to the compiler's value vocabulary.
pub fn scalar_result(
    program: &TerminalProgram<'_>,
    value: TerminalScalarValue,
) -> Result<BuildTimeValue, String> {
    let owner = closed_types(program)?;
    scalar_result_with_catalog(owner, program, value)
}

fn scalar_result_with_catalog(
    owner: &terminal_codec::ClosedTypeCatalog,
    program: &TerminalProgram<'_>,
    value: TerminalScalarValue,
) -> Result<BuildTimeValue, String> {
    match value {
        TerminalScalarValue::UnsizedBoolean(value) | TerminalScalarValue::BooleanBits(value, _) => {
            Ok(BuildTimeValue::Bool(value))
        }
        TerminalScalarValue::IeeeFloat(value) => Ok(BuildTimeValue::Float(value)),
        TerminalScalarValue::UndeterminedNaN(format) => Ok(BuildTimeValue::UndeterminedNaN(format)),
        TerminalScalarValue::Integer { value, scalar_type } => {
            if scalar_type.width().is_none() {
                return integer_value(value);
            }
            let integer = owner.integer(scalar_type).map_err(|error| {
                format!("Terminal result scalar is not in its published type owner: {error:?}")
            })?;
            if integer.bits() > 64 {
                return Err(
                    "Terminal result scalar is outside the compiler-owned vocabulary".into(),
                );
            }
            integer_value(value)
        }
        TerminalScalarValue::Callable {
            contract,
            descriptor,
        } => static_callable(program, contract, descriptor),
        TerminalScalarValue::WideInteger { .. } | TerminalScalarValue::HostAddress { .. } => {
            Err("Terminal result scalar is outside the compiler-owned vocabulary".into())
        }
    }
}

fn integer_value(value: IntegerValue) -> Result<BuildTimeValue, String> {
    Ok(BuildTimeValue::Int(match value {
        IntegerValue::Signed(value) => {
            i64::try_from(value).map_err(|_| "Terminal result signed integer exceeds i64")?
        }
        IntegerValue::Unsigned(value) => {
            u64::try_from(value).map_err(|_| "Terminal result unsigned integer exceeds u64")? as i64
        }
    }))
}

fn write_scalar(
    owner: &terminal_codec::ClosedTypeCatalog,
    scalar: ScalarType,
    stored_scalar: ScalarType,
    value: &BuildTimeValue,
    path: &[Path],
    values: &mut Vec<TerminalBoundaryStorageValue>,
) -> Result<(), String> {
    owner.scalar(stored_scalar).map_err(|error| {
        format!("Terminal stored scalar is not in its published type owner: {error:?}")
    })?;
    let value = scalar_value(owner, scalar, value)?;
    values.push(TerminalBoundaryStorageValue {
        path: path.to_vec(),
        contents: TerminalStorageContents::Scalar {
            value,
            stored_scalar,
        },
    });
    Ok(())
}

// Invocation arguments are minted at `position + 1` in `invocations.rs`,
// giving O(1) direct indexing. Other callers may supply sparse identities with
// several distinct structural types per identity, which we require in strict
// `(opaque_identity, structural_type)` order for binary search.
enum OpaqueInputs<'a> {
    Invocation {
        arguments: &'a [TerminalStructuralValue],
        values: &'a [BuildTimeValue],
    },
    Ordered(&'a [(&'a TerminalStructuralValue, &'a BuildTimeValue)]),
}

fn opaque_key(input: &TerminalStructuralValue) -> (u64, StructuralTypeId) {
    (input.opaque_identity, input.structural_type)
}

impl<'a> OpaqueInputs<'a> {
    fn validate(&self) -> Result<(), &'static str> {
        match self {
            Self::Invocation { arguments, values } if arguments.len() != values.len() => {
                Err("source invocation has unmatched host input parameters")
            }
            Self::Ordered(bindings)
                if bindings
                    .windows(2)
                    .any(|pair| opaque_key(pair[0].0) >= opaque_key(pair[1].0)) =>
            {
                Err("opaque result bindings are not in unique input identity order")
            }
            Self::Invocation { .. } | Self::Ordered(_) => Ok(()),
        }
    }

    fn lookup(
        &self,
        observed: &TerminalStructuralValue,
    ) -> Result<&'a BuildTimeValue, &'static str> {
        const ABSENT: &str = "opaque result has no actual supplying context";
        let key = opaque_key(observed);
        let (input, value) = match self {
            Self::Invocation { arguments, values } => {
                let index = observed
                    .opaque_identity
                    .checked_sub(1)
                    .and_then(|index| usize::try_from(index).ok())
                    .ok_or(ABSENT)?;
                let input = arguments.get(index).ok_or(ABSENT)?;
                if opaque_key(input) != key {
                    return Err(ABSENT);
                }
                (input, values.get(index).ok_or(ABSENT)?)
            }
            Self::Ordered(bindings) => {
                let index = lookup_sorted_by_key(bindings, &key, |(input, _)| opaque_key(input))
                    .map_err(|_| ABSENT)?;
                bindings[index]
            }
        };
        if input != observed {
            return Err("opaque result changed its retained context custody");
        }
        Ok(value)
    }
}

pub(super) fn invocation_result_value(
    instance: &TerminalInstance<'_, '_>,
    structural_type: StructuralTypeId,
    arguments: &[TerminalStructuralValue],
    values: &[BuildTimeValue],
) -> Result<BuildTimeValue, String> {
    project_result(
        instance,
        structural_type,
        &OpaqueInputs::Invocation { arguments, values },
    )
}

pub fn result_value(
    instance: &TerminalInstance<'_, '_>,
    structural_type: StructuralTypeId,
    opaque_inputs: &[(&TerminalStructuralValue, &BuildTimeValue)],
) -> Result<BuildTimeValue, String> {
    project_result(
        instance,
        structural_type,
        &OpaqueInputs::Ordered(opaque_inputs),
    )
}

fn project_result(
    instance: &TerminalInstance<'_, '_>,
    structural_type: StructuralTypeId,
    opaque_inputs: &OpaqueInputs<'_>,
) -> Result<BuildTimeValue, String> {
    let owner = closed_types(instance.program())?;
    opaque_inputs.validate()?;
    let cursor = instance
        .observation_cursor(TerminalObservationRoot::Result)
        .map_err(|error| format!("Terminal result contents: {error:?}"))?;
    let mut walker = cursor.direct_walker(structural_type);
    read_structural(
        instance.program(),
        owner,
        &cursor,
        walker.as_mut(),
        structural_type,
        &mut Vec::new(),
        opaque_inputs,
    )
}

/// Read a field from a typed borrowed argument at the interpreter state its caller requires.
pub fn field_value(
    instance: &TerminalInstance<'_, '_>,
    root: TerminalObservationRoot,
    field: &StructuralFieldDeclaration,
) -> Result<BuildTimeValue, String> {
    let owner = closed_types(instance.program())?;
    if field.relevance.is_erased() {
        return Err("cannot project an erased field".to_owned());
    }
    let cursor = instance
        .observation_cursor(root)
        .map_err(|error| format!("Terminal result contents: {error:?}"))?;
    let mut path = vec![Path::Field(field.id)];
    match field.field_type {
        StructuralFieldType::Structural(child) => read_structural(
            instance.program(),
            owner,
            &cursor,
            None,
            child,
            &mut path,
            &OpaqueInputs::Ordered(&[]),
        ),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => {
            read_leaf(instance.program(), owner, &cursor, &path)
        }
    }
}

fn read_structural(
    program: &TerminalProgram<'_>,
    owner: &terminal_codec::ClosedTypeCatalog,
    cursor: &terminal_interpreter::TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut terminal_interpreter::TerminalStorageWalker<'_, '_>>,
    structural_type: StructuralTypeId,
    path: &mut Vec<Path>,
    opaque_inputs: &OpaqueInputs<'_>,
) -> Result<BuildTimeValue, String> {
    let declaration = program
        .structural_type(structural_type)
        .ok_or("Terminal result lost its structural declaration")?;
    match &declaration.shape {
        StructuralTypeShape::TypeParameter => {
            Err("generic result needs a closed application before build-time observation".into())
        }
        StructuralTypeShape::BorrowingOpaque { .. } => {
            Err("build-time observation cannot expose an opaque owner's borrowed contents".into())
        }
        StructuralTypeShape::Opaque => {
            let observed = cursor
                .observe(path)
                .map_err(|error| format!("Terminal opaque result: {error:?}"))?;
            let TerminalStorageObservationValue::Opaque(observed) = observed else {
                return Err("opaque result has no supplying host value".into());
            };
            Ok(opaque_inputs.lookup(&observed)?.clone())
        }
        StructuralTypeShape::Record {
            fields,
            storage: terminal_psi::StructuralRecordStorage::FiniteFamily,
        } => read_finite_family_callable(program, cursor, fields, path),
        StructuralTypeShape::Record { fields, .. } => Ok(BuildTimeValue::Struct {
            type_name: Box::from(label(program, declaration.identity)?),
            fields: read_fields(
                program,
                owner,
                cursor,
                walker,
                fields,
                path,
                opaque_inputs,
                None,
            )?,
        }),
        StructuralTypeShape::Sum { cases } => {
            let selected = if let Some(walker) = walker.as_deref() {
                walker
                    .observe_sum_case(structural_type)
                    .map_err(|error| format!("Terminal result tag: {error:?}"))?
            } else {
                let observed = cursor
                    .observe(path)
                    .map_err(|error| format!("Terminal result tag: {error:?}"))?;
                let TerminalStorageObservationValue::Storage(TerminalStorageContents::Case(
                    selected,
                )) = observed
                else {
                    return Err("Terminal result has no active case".into());
                };
                selected
            };
            let case = cases
                .iter()
                .find(|case| case.id == selected)
                .ok_or("Terminal result case is outside its declaration")?;
            path.push(Path::Case(selected));
            let payload = read_fields(
                program,
                owner,
                cursor,
                walker,
                &case.fields,
                path,
                opaque_inputs,
                Some(selected),
            );
            path.pop();
            Ok(BuildTimeValue::Case {
                variant: Box::from(label(program, case.identity)?),
                payload: payload?,
            })
        }
        StructuralTypeShape::ElementView { element, .. } => {
            let length = cursor
                .sequence_length(path)
                .map_err(|error| format!("Terminal result sequence backing: {error:?}"))?;
            let count = usize::try_from(length)
                .map_err(|_| "Terminal result sequence extent exceeds usize")?;
            let mut elements = Vec::new();
            elements
                .try_reserve_exact(count)
                .map_err(|reason| format!("Terminal result sequence snapshot: {reason}"))?;
            let mut element_path = Vec::new();
            for ordinal in 0..length {
                let element_cursor = cursor
                    .descend_element(path, ordinal)
                    .map_err(|error| format!("Terminal result element {ordinal}: {error:?}"))?;
                let mut element_walker = element_cursor.direct_walker(*element);
                element_path.clear();
                let result = read_structural(
                    program,
                    owner,
                    &element_cursor,
                    element_walker.as_mut(),
                    *element,
                    &mut element_path,
                    opaque_inputs,
                );
                elements
                    .push(result.map_err(|reason| {
                        format!("Terminal result element {ordinal}: {reason}")
                    })?);
            }
            Ok(BuildTimeValue::Array(elements))
        }
        StructuralTypeShape::FixedArray { element, length } => {
            let length = length
                .literal()
                .ok_or("Terminal result array extent is not closed")?;
            let count = usize::try_from(length)
                .map_err(|_| "Terminal result array extent exceeds usize")?;
            let mut elements = Vec::new();
            elements
                .try_reserve_exact(count)
                .map_err(|reason| format!("Terminal result array snapshot: {reason}"))?;
            for ordinal in 0..length {
                path.push(Path::FixedIndex(ordinal));
                if let Some(walker) = walker.as_deref_mut() {
                    walker.push_index(ordinal);
                }
                let result = read_structural(
                    program,
                    owner,
                    cursor,
                    walker.as_deref_mut(),
                    *element,
                    path,
                    opaque_inputs,
                );
                if let Some(walker) = walker.as_deref_mut() {
                    walker.pop();
                }
                path.pop();
                elements
                    .push(result.map_err(|reason| {
                        format!("Terminal result element {ordinal}: {reason}")
                    })?);
            }
            Ok(BuildTimeValue::Array(elements))
        }
        StructuralTypeShape::PrimitiveScalar(scalar) => {
            if let Some(walker) = walker.as_deref()
                && let Some(observed) = walker.observe_primitive_scalar(declaration, *scalar)
            {
                return match observed
                    .map_err(|error| format!("Terminal result contents: {error:?}"))?
                {
                    TerminalStorageContents::Scalar { value, .. } => {
                        scalar_result_with_catalog(owner, program, value)
                    }
                    TerminalStorageContents::Case(_)
                    | TerminalStorageContents::Bytes(_)
                    | TerminalStorageContents::Elements { .. } => {
                        Err("Terminal result leaf is outside the compiler-owned vocabulary".into())
                    }
                };
            }
            read_leaf(program, owner, cursor, path)
        }
        StructuralTypeShape::ByteSequence(_) => read_leaf(program, owner, cursor, path),
        StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_) => {
            Err("internal compiler error: Psi result has no plain value representation".into())
        }
    }
}

fn read_fields(
    program: &TerminalProgram<'_>,
    owner: &terminal_codec::ClosedTypeCatalog,
    cursor: &terminal_interpreter::TerminalStorageCursor<'_, '_>,
    mut walker: Option<&mut terminal_interpreter::TerminalStorageWalker<'_, '_>>,
    fields: &[StructuralFieldDeclaration],
    path: &mut Vec<Path>,
    opaque_inputs: &OpaqueInputs<'_>,
    payload_case: Option<semantic_vocabulary::StructuralCaseId>,
) -> Result<Vec<(Box<str>, BuildTimeValue)>, String> {
    let mut values = Vec::with_capacity(fields.len());
    for field in fields {
        if field.relevance.is_erased() {
            return Err("Terminal result cannot publish erased evidence".into());
        }
        path.push(Path::Field(field.id));
        let value = match field.field_type {
            StructuralFieldType::Structural(child) => {
                if let Some(walker) = walker.as_deref_mut() {
                    if let Some(case) = payload_case {
                        walker.push_case(case);
                    }
                    walker.push_field(field.identity);
                }
                let result = read_structural(
                    program,
                    owner,
                    cursor,
                    walker.as_deref_mut(),
                    child,
                    path,
                    opaque_inputs,
                );
                if let Some(walker) = walker.as_deref_mut() {
                    walker.pop();
                    if payload_case.is_some() {
                        walker.pop();
                    }
                }
                result
            }
            StructuralFieldType::Scalar(_)
            | StructuralFieldType::Atomic(_)
            | StructuralFieldType::AtomicBoundedInteger(_)
            | StructuralFieldType::BoundedInteger(_)
            | StructuralFieldType::RefinedScalar(_)
            | StructuralFieldType::IeeeFloat(_)
                if walker.is_some() =>
            {
                match walker
                    .as_deref()
                    .expect("checked Some above")
                    .observe_scalar_field(fields, field, payload_case.is_some())
                    .map_err(|error| format!("Terminal result contents: {error:?}"))?
                {
                    TerminalStorageContents::Scalar { value, .. } => {
                        scalar_result_with_catalog(owner, program, value)
                    }
                    TerminalStorageContents::Case(_)
                    | TerminalStorageContents::Bytes(_)
                    | TerminalStorageContents::Elements { .. } => {
                        Err("Terminal result leaf is outside the compiler-owned vocabulary".into())
                    }
                }
            }
            StructuralFieldType::Scalar(_)
            | StructuralFieldType::Atomic(_)
            | StructuralFieldType::AtomicBoundedInteger(_)
            | StructuralFieldType::BoundedInteger(_)
            | StructuralFieldType::RefinedScalar(_)
            | StructuralFieldType::IeeeFloat(_)
            | StructuralFieldType::ByteSequence(_)
            | StructuralFieldType::PredicateByteSequence { .. }
            | StructuralFieldType::Erased { .. } => read_leaf(program, owner, cursor, path),
        };
        path.pop();
        let name = label(program, field.identity)?;
        let value = value.map_err(|reason| format!("Terminal result field `{name}`: {reason}"))?;
        values.push((Box::from(name), value));
    }
    Ok(values)
}

fn read_leaf(
    program: &TerminalProgram<'_>,
    owner: &terminal_codec::ClosedTypeCatalog,
    cursor: &terminal_interpreter::TerminalStorageCursor<'_, '_>,
    path: &[Path],
) -> Result<BuildTimeValue, String> {
    match cursor
        .observe(path)
        .map_err(|error| format!("Terminal result contents: {error:?}"))?
    {
        TerminalStorageObservationValue::Bytes(bytes) => {
            let mut copied = vec![0; bytes.len()];
            bytes
                .copy_to(&mut copied)
                .map_err(|error| format!("Terminal result bytes: {error:?}"))?;
            Ok(BuildTimeValue::Text(copied))
        }
        TerminalStorageObservationValue::Storage(TerminalStorageContents::Scalar {
            value, ..
        }) => scalar_result_with_catalog(owner, program, value),
        TerminalStorageObservationValue::Storage(
            TerminalStorageContents::Case(_)
            | TerminalStorageContents::Bytes(_)
            | TerminalStorageContents::Elements { .. },
        )
        | TerminalStorageObservationValue::Opaque(_) => {
            Err("Terminal result leaf is outside the compiler-owned vocabulary".into())
        }
    }
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType};
    use terminal_psi::{
        StructuralMultiplicity, StructuralTypeDeclaration, TerminalIdentityTableBuilder,
        TerminalModule,
    };

    fn opaque_input(identity: u64, structural_type: u64) -> TerminalStructuralValue {
        TerminalStructuralValue::minted(
            identity,
            StructuralTypeId::new(structural_type).unwrap(),
            Vec::new(),
        )
    }

    #[test]
    fn invocation_inputs_use_one_based_identity_and_exact_custody() {
        let arguments = [opaque_input(1, 2), opaque_input(2, u64::MAX)];
        let values = [BuildTimeValue::Int(10), BuildTimeValue::Int(20)];
        let inputs = OpaqueInputs::Invocation {
            arguments: &arguments,
            values: &values,
        };
        inputs.validate().unwrap();
        for (argument, value) in arguments.iter().zip(&values) {
            assert!(std::ptr::eq(inputs.lookup(argument).unwrap(), value));
        }
        for missing in [
            opaque_input(0, 2),
            opaque_input(2, 2),
            opaque_input(u64::MAX, 2),
        ] {
            assert_eq!(
                inputs.lookup(&missing),
                Err("opaque result has no actual supplying context")
            );
        }
        let mut changed = arguments[1].clone();
        changed
            .qualifications
            .push(semantic_vocabulary::StructuralDomainId::new(1).unwrap());
        assert_eq!(
            inputs.lookup(&changed),
            Err("opaque result changed its retained context custody")
        );
        assert!(
            OpaqueInputs::Invocation {
                arguments: &arguments,
                values: &values[..1]
            }
            .validate()
            .is_err()
        );
    }

    #[test]
    fn ordered_opaque_bindings_keep_the_full_structural_type() {
        assert!(StructuralTypeId::new(0).is_none());
        let first = opaque_input(10, 1);
        let low = opaque_input(20, 2);
        let high = opaque_input(20, (1 << 32) + 2);
        let last = opaque_input(40, u64::MAX);
        let bindings = [
            (&first, &BuildTimeValue::Int(0)),
            (&low, &BuildTimeValue::Int(1)),
            (&high, &BuildTimeValue::Int(2)),
            (&last, &BuildTimeValue::Int(3)),
        ];
        let inputs = OpaqueInputs::Ordered(&bindings);
        inputs.validate().unwrap();
        for (argument, value) in bindings {
            assert_eq!(inputs.lookup(argument), Ok(value));
        }
        for missing in [opaque_input(5, 1), opaque_input(20, 3), opaque_input(50, 2)] {
            assert!(inputs.lookup(&missing).is_err());
        }
        assert!(
            OpaqueInputs::Ordered(&[bindings[1], bindings[1]])
                .validate()
                .is_err()
        );
        assert!(
            OpaqueInputs::Ordered(&[bindings[2], bindings[1]])
                .validate()
                .is_err()
        );
        assert!(OpaqueInputs::Ordered(&[]).lookup(&first).is_err());
        assert_eq!(
            OpaqueInputs::Ordered(&bindings[..1]).lookup(&first),
            Ok(bindings[0].1)
        );
    }

    fn integer_formal(
        sign: IntegerSign,
        bits: u16,
    ) -> (TerminalProgram<'static>, StructuralTypeId) {
        let integer = IntegerType::new(sign, bits).unwrap();
        let mut identities = TerminalIdentityTableBuilder::default();
        let identity = identities.intern("integer_input");
        let id = StructuralTypeId::new(1).unwrap();
        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id,
                identity,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer)),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
        (
            {
                let record =
                    terminal_codec::build_identity_optimization_execution_record(closed.module())
                        .unwrap();
                let artifact = terminal_codec::CanonicalTerminalArtifact::from_closed_parts(
                    closed, record, None,
                )
                .unwrap();
                TerminalProgram::retain(artifact.retain_code()).unwrap()
            },
            id,
        )
    }

    #[test]
    fn projected_integer_inputs_respect_the_published_width() {
        use IntegerSign::{Signed, Unsigned};
        for (sign, low, high, under, over) in
            [(Signed, -128, 127, -129, 128), (Unsigned, 0, 255, -1, 256)]
        {
            let (program, id) = integer_formal(sign, 8);
            for input in [low, high] {
                input_contents(&program, 0, id, &BuildTimeValue::Int(input)).unwrap();
            }
            for input in [under, over] {
                assert!(
                    input_contents(&program, 0, id, &BuildTimeValue::Int(input)).is_err(),
                    "{sign:?} 8-bit formal accepted {input}"
                );
            }
        }
        // Build integers carry the full unsigned 64-bit result in an i64.
        let (program, id) = integer_formal(Unsigned, 64);
        let contents = input_contents(&program, 0, id, &BuildTimeValue::Int(-1)).unwrap();
        assert!(
            matches!(&contents.values[..], [TerminalBoundaryStorageValue {
            contents: TerminalStorageContents::Scalar {
                value: TerminalScalarValue::Integer { value: IntegerValue::Unsigned(bits), .. }, ..
            }, ..
        }] if *bits == u128::from(u64::MAX))
        );
    }

    fn record_formal(field_names: &[&str]) -> (TerminalProgram<'static>, StructuralTypeId) {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let mut identities = TerminalIdentityTableBuilder::default();
        let record_identity = identities.intern("RecordInput");
        let id = StructuralTypeId::new(1).unwrap();
        let fields = field_names
            .iter()
            .enumerate()
            .map(|(field_index, name)| StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: semantic_vocabulary::StructuralFieldId::new((field_index + 1) as u64).unwrap(),
                identity: identities.intern(name),
                field_type: StructuralFieldType::Scalar(ScalarType::Integer(integer)),
                storage: None,
                relevance: Default::default(),
            })
            .collect();
        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id,
                identity: record_identity,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields,
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
        let record =
            terminal_codec::build_identity_optimization_execution_record(closed.module()).unwrap();
        let artifact =
            terminal_codec::CanonicalTerminalArtifact::from_closed_parts(closed, record, None)
                .unwrap();
        (TerminalProgram::retain(artifact.retain_code()).unwrap(), id)
    }

    #[test]
    fn write_fields_handles_large_out_of_order_records_and_rejects_missing_or_duplicate() {
        let names = ["alpha", "beta", "gamma", "delta", "epsilon", "zeta"];
        let (program, id) = record_formal(&names);

        let out_of_order = BuildTimeValue::Struct {
            type_name: "RecordInput".into(),
            fields: vec![
                ("zeta".into(), BuildTimeValue::Int(6)),
                ("gamma".into(), BuildTimeValue::Int(3)),
                ("alpha".into(), BuildTimeValue::Int(1)),
                ("epsilon".into(), BuildTimeValue::Int(5)),
                ("beta".into(), BuildTimeValue::Int(2)),
                ("delta".into(), BuildTimeValue::Int(4)),
            ],
        };
        let projected = input_contents(&program, 0, id, &out_of_order).unwrap();
        assert_eq!(projected.values.len(), 6);
        for (field_index, entry) in projected.values.iter().enumerate() {
            assert!(matches!(
                entry.contents,
                TerminalStorageContents::Scalar {
                    value: TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(number),
                        ..
                    },
                    ..
                } if number == (field_index as u128 + 1)
            ));
        }

        let duplicate = BuildTimeValue::Struct {
            type_name: "RecordInput".into(),
            fields: vec![
                ("alpha".into(), BuildTimeValue::Int(1)),
                ("alpha".into(), BuildTimeValue::Int(2)),
                ("gamma".into(), BuildTimeValue::Int(3)),
                ("delta".into(), BuildTimeValue::Int(4)),
                ("epsilon".into(), BuildTimeValue::Int(5)),
                ("zeta".into(), BuildTimeValue::Int(6)),
            ],
        };
        let duplicate_error = input_contents(&program, 0, id, &duplicate).unwrap_err();
        assert!(duplicate_error.contains("repeats `alpha`"));

        let missing = BuildTimeValue::Struct {
            type_name: "RecordInput".into(),
            fields: vec![
                ("alpha".into(), BuildTimeValue::Int(1)),
                ("other".into(), BuildTimeValue::Int(2)),
                ("gamma".into(), BuildTimeValue::Int(3)),
                ("delta".into(), BuildTimeValue::Int(4)),
                ("epsilon".into(), BuildTimeValue::Int(5)),
                ("zeta".into(), BuildTimeValue::Int(6)),
            ],
        };
        let missing_error = input_contents(&program, 0, id, &missing).unwrap_err();
        assert!(missing_error.contains("missing `beta`"));
    }
}
