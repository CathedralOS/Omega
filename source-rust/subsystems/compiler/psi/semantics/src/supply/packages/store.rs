// Support file for `packages`: validates dependent field stores into an opened
// package, ensuring the written value comes from a live projection under the
// same witness tuple.
use super::*;

pub(super) fn checked_store(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    index: u32,
    field: StructuralFieldId,
    projected: &ProjectedOrigins,
) -> Result<StructuralFieldType, &'static str> {
    let opened = opening(module, machine.id, index)?;
    let (destination, path, selected, source, actual) = match &operation.kind {
        OperationKind::StoreStructuralField {
            destination,
            path,
            field,
            value,
            ..
        } => {
            if value.access != StructuralAccess::Owned || !value.path.is_empty() {
                return Err("a package field store needs a whole projected reference");
            }
            let value_type = argument_type(type_index, machine, value)
                .ok_or("a package field store has no source type")?;
            (
                *destination,
                path,
                *field,
                Projected::Reference(value.place),
                StructuralFieldType::Structural(value_type),
            )
        }
        OperationKind::StructuralScalarFieldStore {
            destination,
            path,
            field,
            value,
            range_obligation: None,
        } => {
            let Some(value_type @ ScalarType::Callable(_)) = scalar_type(machine, *value) else {
                return Err("a package scalar field store needs a projected callable");
            };
            (
                *destination,
                path,
                Some(*field),
                Projected::Descriptor(*value),
                StructuralFieldType::Scalar(value_type),
            )
        }
        _ => return Err("a package field store site needs an ordinary field store"),
    };
    let declaration = fields_indexed(type_index, opened.record)?
        .iter()
        .find(|row| row.id == field && !row.relevance.is_erased())
        .ok_or("a package store names an absent field")?;
    let parent = match selected {
        Some(selected) if selected == field => path.as_slice(),
        None => {
            let Some((StructuralPathSegment::Field(identity), parent)) = path.split_last() else {
                return Err("a package store must select its declared destination field");
            };
            if *identity != declaration.identity {
                return Err("a package store writes another destination field");
            }
            parent
        }
        _ => return Err("a package store writes another destination field"),
    };
    if !super::subjects::same_storage_at(module, machine, operation, opened, destination, parent)
        || enters_package(
            module,
            type_index,
            machine,
            terminal_psi::OperationProjection {
                root: destination,
                path: parent,
                field: None,
            },
        )
    {
        return Err("a package field store writes outside its checked opening");
    }
    let &(origin, producer) = projected
        .get(&(machine.id, source))
        .ok_or("a package field store has no projected source")?;
    let materialized = match source {
        Projected::Reference(place) => Some(place),
        Projected::Descriptor(_) => None,
        // An owned carrier moved out of a package is not a projected reference
        // or descriptor and cannot be stored back through this witness-checked
        // field-store path.
        Projected::Owner(_) => {
            return Err("a moved owner is not a projected reference for this store");
        }
    };
    let source = opening(module, machine.id, origin)?;
    if source.record != opened.record
        || source.witnesses != opened.witnesses
        || !versions::same_storage_version(
            module,
            type_index,
            machine,
            source,
            producer,
            operation.id,
            materialized,
        )
    {
        return Err("a package field store mixes openings or uses a stale projection");
    }
    let schema = schema(module, opened.record)?;
    let substitution = Substitution {
        type_index,
        public: &schema.witnesses,
        actual: &opened.witnesses,
    };
    if !fields::uses_any_witness(
        module,
        type_index,
        &declaration.field_type,
        &schema.witnesses,
    ) || !substitution.admits(module, &declaration.field_type, &actual)
    {
        return Err("a package field store changes the destination's witness type");
    }
    Ok(actual)
}
