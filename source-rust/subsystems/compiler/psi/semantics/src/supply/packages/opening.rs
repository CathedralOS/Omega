// Support file for `packages`: checks projections out of an opened package and
// verifies that evaluated package invocations use a live descriptor and
// matching operands from the same opening.
use super::*;

pub(super) fn projection(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    index: u32,
    field: StructuralFieldId,
    checked: &mut CheckedPackageSites,
) -> Result<Projected, &'static str> {
    let opened = opening(module, machine.id, index)?;
    let schema = schema(module, opened.record)?;
    let declaration = fields_indexed(type_index, opened.record)?
        .iter()
        .find(|decl| decl.id == field && !decl.relevance.is_erased())
        .ok_or("package projection names an absent field")?;
    let (source, path) = match &operation.kind {
        OperationKind::PrimitiveScalarRead { source, path }
        | OperationKind::StructuralLeafCopy { source, path } => (source, path.as_slice()),
        OperationKind::MoveStructuralValue { source }
            if source.access == StructuralAccess::Owned =>
        {
            (&source.place, source.path.as_slice())
        }
        OperationKind::MoveStructuralField {
            source,
            path,
            field: None,
        } => (source, path.as_slice()),
        _ => return Err("package projection requires a typed field read"),
    };
    let Some((StructuralPathSegment::Field(identity), parent)) = path.split_last() else {
        return Err("package projection does not read a field");
    };
    if *identity != declaration.identity
        || !subjects::same_storage_at(module, machine, operation, opened, *source, parent)
    {
        return Err("package projection reads a field of another subject");
    }
    let (projected, actual) = match &operation.kind {
        OperationKind::PrimitiveScalarRead { .. } => {
            let value = operation
                .result
                .scalar()
                .ok_or("package descriptor projection lacks a scalar result")?;
            let ScalarType::Callable(contract) = value.scalar_type else {
                return Err("projected value is not callable");
            };
            checked
                .descriptors
                .insert((machine.id, operation.id), (index, contract));
            (
                Projected::Descriptor(value.id),
                StructuralFieldType::Scalar(value.scalar_type),
            )
        }
        OperationKind::StructuralLeafCopy { .. } => {
            let value = operation
                .result
                .structural()
                .ok_or("package field copy lacks a structural result")?;
            let value_type = type_index
                .find(value.structural_type)
                .ok_or("opened reference has no type")?;
            if !matches!(
                value_type.shape,
                StructuralTypeShape::Reference {
                    access: StructuralAccess::SharedBorrow,
                    ..
                }
            ) {
                return Err("only shared references can be copied from an opened package");
            }
            (
                Projected::Reference(value.place),
                StructuralFieldType::Structural(value.structural_type),
            )
        }
        OperationKind::MoveStructuralValue { .. } | OperationKind::MoveStructuralField { .. } => {
            let public = declaration
                .field_type
                .as_structural()
                .ok_or("moved package field is not structural")?;
            if !schema
                .witnesses
                .iter()
                .any(|&witness| fields::nominal_uses(module, type_index, public, witness))
            {
                return Err("a consuming package projection requires a witness-indexed carrier");
            }
            let value = operation
                .result
                .structural()
                .ok_or("moved package field has no owner result")?;
            (
                Projected::Owner(value.place),
                StructuralFieldType::Structural(value.structural_type),
            )
        }
        _ => unreachable!("checked package projection operation"),
    };
    let substitution = Substitution {
        type_index,
        public: &schema.witnesses,
        actual: &opened.witnesses,
    };
    if !substitution.admits(module, &declaration.field_type, &actual) {
        return Err("package projection publishes a type outside its opening");
    }
    checked
        .fields
        .insert((machine.id, operation.id, field), actual);
    checked
        .projected_fields
        .insert((machine.id, operation.id), field);
    Ok(projected)
}

/// Checking the witness of a shared input may follow copies. Proving that a
/// call spared the stored reference requires the original storage address.
#[derive(Clone, Copy)]
pub(super) enum FieldMatch {
    StoredReference,
    Witness,
}

/// Read the stored reference of this package or an alias of that same home.
pub(super) fn subject_reference(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    opening: &TerminalPackageOpening,
    argument: &StructuralArgument,
    required: FieldMatch,
) -> Option<(StructuralTypeId, StructuralAccess)> {
    let (StructuralPathSegment::Referent, stored) = argument.path.split_last()? else {
        return None;
    };
    for (segment_index, segment) in stored.iter().enumerate() {
        let StructuralPathSegment::Field(id) = segment else {
            continue;
        };
        let prefix = &stored[..segment_index];
        let same =
            subjects::same_storage_at(module, machine, operation, opening, argument.place, prefix);
        if !(same
            || matches!(required, FieldMatch::Witness)
                && argument.access == StructuralAccess::SharedBorrow
                && subjects::copies_value_at(
                    module,
                    machine,
                    operation,
                    opening,
                    argument.place,
                    prefix,
                ))
        {
            continue;
        }
        let field = fields_indexed(type_index, opening.record)
            .ok()?
            .iter()
            .find(|field| field.identity == *id && !field.relevance.is_erased())?;
        let reference = crate::inline_descriptor_type(
            type_index,
            field.field_type.as_structural()?,
            &stored[segment_index + 1..],
        )?;
        if let StructuralTypeShape::Reference { referent, access } = reference.shape {
            return Some((referent, access));
        }
        return None;
    }
    None
}

/// A returned owner gets the descriptor's opening when the call's complete
/// public result, including the custody at every field path, matches it.
pub(super) fn returned_owner(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    index: u32,
) -> Option<Projected> {
    let call = operation.kind.callable_invocation()?;
    let result = operation.result.structural()?;
    let opened = opening(module, machine.id, index).ok()?;
    let contract = module.execution.callables.contract(call.contract)?;
    (contract.result.matches_operation_result(&operation.result)
        && opened.witnesses.iter().any(|&witness| {
            fields::nominal_uses(module, type_index, result.structural_type, witness)
        }))
    .then_some(Projected::Owner(result.place))
}

pub(super) fn invocation(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    index: u32,
    projected: &ProjectedOrigins,
    checked: &mut CheckedPackageSites,
) -> Result<CallableContractId, &'static str> {
    let opened = opening(module, machine.id, index)?;
    let OperationKind::CallMachine {
        callee,
        contract,
        structural_arguments,
        ..
    } = &operation.kind
    else {
        return Err("package invocation is not an evaluated machine call");
    };
    let Some(&(origin, producer)) = projected.get(&(machine.id, Projected::Descriptor(*callee)))
    else {
        return Err("package invocation has no projected descriptor");
    };
    if origin != index
        || !versions::same_storage_version(
            module,
            type_index,
            machine,
            opened,
            producer,
            operation.id,
            None,
        )
    {
        return Err("package invocation has a different opening or stale descriptor");
    }
    let interface = module
        .execution
        .callables
        .contract(*contract)
        .ok_or("package invocation lacks a callable contract")?;
    if interface.structural_parameters.len() != structural_arguments.len()
        || scalar_type(machine, *callee) != Some(ScalarType::Callable(*contract))
    {
        return Err("package call differs from its projected callable");
    }
    let schema = schema(module, opened.record)?;
    for (parameter_index, (formal, arg)) in interface
        .structural_parameters
        .iter()
        .zip(structural_arguments)
        .enumerate()
    {
        // Three witness-dependent parameter shapes are checked here:
        // 1. Owned witness-indexed carrier: must be the complete projected
        //    owner from this same opening.
        // 2. Borrowed witness-indexed carrier: either a borrow of a projected
        //    owner from this opening, or a direct field borrow of the opened
        //    package subject.
        // 3. Direct witness referent (below): must borrow through a stored
        //    reference of this opening (or a value-equivalent copy).
        if opened.witnesses.iter().any(|&witness| {
            fields::nominal_uses(module, type_index, formal.structural_type, witness)
        }) {
            if formal.access == StructuralAccess::Owned {
                if arg.access != StructuralAccess::Owned
                    || !arg.path.is_empty()
                    || machine.structural_place_type(arg.place) != Some(formal.structural_type)
                {
                    return Err("package consuming call requires its complete opened owner");
                }
                let (origin, _) =
                    owned::origin(module, machine, projected, arg.place, operation.id)
                        .ok_or("package consuming call lacks its owner projection")?;
                if origin != index {
                    return Err(
                        "package consuming call uses an owner from a different or stale opening",
                    );
                }
                checked.arguments.insert(
                    (machine.id, operation.id, parameter_index),
                    (formal.structural_type, StructuralAccess::Owned),
                );
                continue;
            }
            if arg.access != formal.access {
                return Err("package borrowed owner argument differs from its opened parameter");
            }
            if arg.path.is_empty()
                && machine.structural_place_type(arg.place) == Some(formal.structural_type)
            {
                let (origin, _) =
                    owned::origin(module, machine, projected, arg.place, operation.id)
                        .ok_or("package borrowed owner call lacks its owner projection")?;
                if origin != index {
                    return Err(
                        "package borrowed owner call uses an owner from a different or stale opening",
                    );
                }
                checked.arguments.insert(
                    (machine.id, operation.id, parameter_index),
                    (formal.structural_type, formal.access),
                );
                continue;
            }
            let Some((StructuralPathSegment::Field(identity), parent)) = arg.path.split_last()
            else {
                return Err(
                    "package borrowed owner call requires its opened owner or package field",
                );
            };
            if !subjects::same_storage_at(module, machine, operation, opened, arg.place, parent) {
                return Err("package borrowed owner call borrows a field of another subject");
            }
            let declaration = fields_indexed(type_index, opened.record)?
                .iter()
                .find(|decl| decl.identity == *identity && !decl.relevance.is_erased())
                .ok_or("package borrowed owner call names an absent field")?;
            let public = declaration
                .field_type
                .as_structural()
                .ok_or("borrowed package field is not structural")?;
            let substitution = Substitution {
                type_index,
                public: &schema.witnesses,
                actual: &opened.witnesses,
            };
            if !substitution.admits(
                module,
                &declaration.field_type,
                &StructuralFieldType::Structural(formal.structural_type),
            ) {
                return Err("package borrowed owner argument differs from its opened parameter");
            }
            checked.arguments.insert(
                (machine.id, operation.id, parameter_index),
                (public, formal.access),
            );
            continue;
        }
        let Some(position) = opened
            .witnesses
            .iter()
            .position(|ty| *ty == formal.structural_type)
        else {
            continue;
        };
        let (referent, access) = subject_reference(
            module,
            type_index,
            machine,
            operation,
            opened,
            arg,
            FieldMatch::Witness,
        )
        .ok_or("package argument comes from another opening")?;
        if referent != schema.witnesses[position]
            || !terminal_psi::structural_access_covers(access, arg.access)
            || arg.access != formal.access
        {
            return Err("package argument differs from its opened parameter");
        }
        checked.arguments.insert(
            (machine.id, operation.id, parameter_index),
            (referent, formal.access),
        );
    }
    Ok(*contract)
}
