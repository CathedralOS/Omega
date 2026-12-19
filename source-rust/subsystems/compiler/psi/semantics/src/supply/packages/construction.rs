// Support file for `packages`: checks package record construction
// (`EstablishRecord`) against a single witness tuple, including repacking
// fields projected from a live opening.
use super::*;

pub(super) fn construction(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    witnesses: &[StructuralTypeId],
    abstract_types: &[StructuralTypeId],
    origins: &ProjectedOrigins,
    result: &mut CheckedPackageSites,
) -> Result<(), &'static str> {
    let OperationKind::EstablishRecord { fields: supplied } = &operation.kind else {
        return Err("package construction is not record establishment");
    };
    let record = operation
        .result
        .structural()
        .ok_or("package construction lacks a record result")?
        .structural_type;
    let schema = schema(module, record)?;
    if witnesses.len() != schema.witnesses.len()
        || witnesses.iter().any(|id| type_index.find(*id).is_none())
    {
        return Err("package construction requires the complete concrete witness tuple");
    }
    // A closed construction supplies nominal witness types. Repacking may
    // instead use a live opening's abstract witnesses, whose actual value is
    // known only to the presented package.
    let mut repacked = Vec::new();
    if !abstract_types.is_empty() {
        for (&public, &actual) in schema.witnesses.iter().zip(witnesses) {
            if contains_type_id(abstract_types, actual) {
                if !module
                    .execution
                    .packages
                    .openings
                    .iter()
                    .any(|row| row.machine == machine.id && row.witnesses.contains(&actual))
                {
                    return Err("construction uses an abstract witness outside its opening");
                }
                repacked.push((public, actual));
            }
        }
    }
    let substitutions = Substitution {
        type_index,
        public: &schema.witnesses,
        actual: witnesses,
    };
    let mut declarations = fields_indexed(type_index, record)?
        .iter()
        .filter(|field| !field.relevance.is_erased());
    for field in supplied {
        let declaration = declarations
            .next()
            .filter(|decl| decl.id == field.field)
            .ok_or("package construction fields differ from its declaration")?;
        let actual = match &field.value {
            RecordFieldValue::Scalar { value, .. } | RecordFieldValue::PendingScalar { value } => {
                let ty = scalar_type(machine, *value)
                    .ok_or("package field lacks a unique scalar producer")?;
                if declaration.field_type.scalar_type() == Some(ty) {
                    declaration.field_type.clone()
                } else {
                    StructuralFieldType::Scalar(ty)
                }
            }
            RecordFieldValue::Structural(arg) if arg.access == StructuralAccess::Owned => {
                StructuralFieldType::Structural(
                    argument_type(type_index, machine, arg)
                        .ok_or("package field operand has no structural type")?,
                )
            }
            _ => return Err("package construction does not own its initializer"),
        };
        if !substitutions.admits(module, &declaration.field_type, &actual) {
            // A witness can substitute storage types, never a different
            // termination promise on an embedded callable.
            if let (Some(ScalarType::Callable(required)), Some(ScalarType::Callable(supplied))) =
                (declaration.field_type.scalar_type(), actual.scalar_type())
                && let (Some(expected), Some(found)) = (
                    module.execution.callables.contract(required),
                    module.execution.callables.contract(supplied),
                )
                && (expected.proof.termination != found.proof.termination
                    || expected.envelope.termination != found.envelope.termination)
            {
                return Err(
                    "package callable termination differs from the declared field contract",
                );
            }
            return Err("package field differs from the shared witness substitution");
        }
        for &(public, witness) in &repacked {
            if !fields::uses_witness(module, type_index, &declaration.field_type, public) {
                continue;
            }
            let input = match &field.value {
                RecordFieldValue::Scalar { value, .. }
                | RecordFieldValue::PendingScalar { value } => Projected::Descriptor(*value),
                RecordFieldValue::Structural(arg) if arg.path.is_empty() => {
                    if declaration
                        .field_type
                        .as_structural()
                        .is_some_and(|carrier| {
                            fields::nominal_uses(module, type_index, carrier, public)
                        })
                    {
                        Projected::Owner(arg.place)
                    } else {
                        Projected::Reference(arg.place)
                    }
                }
                _ => return Err("repacked field has no materialized opened operand"),
            };
            let (origin, producer) = match input {
                Projected::Owner(place) => {
                    owned::origin(module, machine, origins, place, operation.id)
                }
                _ => origins.get(&(machine.id, input)).copied(),
            }
            .ok_or("repacked field has no opening origin")?;
            let materialized = match input {
                Projected::Reference(place) => Some(place),
                Projected::Descriptor(_) | Projected::Owner(_) => None,
            };
            let contributor = opening(module, machine.id, origin)?;
            // The owner carries its opening through the checked move. A projected
            // reference or callback must still denote its original storage version.
            if !contributor.witnesses.contains(&witness)
                || !matches!(input, Projected::Owner(_))
                    && !versions::same_storage_version(
                        module,
                        type_index,
                        machine,
                        contributor,
                        producer,
                        operation.id,
                        materialized,
                    )
            {
                return Err("repacked field comes from a different or stale opening");
            }
            result
                .repacked_fields
                .insert((machine.id, operation.id, field.field), producer);
        }
        result
            .fields
            .insert((machine.id, operation.id, field.field), actual);
    }
    if declarations.next().is_some() {
        return Err("package construction omits a field");
    }
    Ok(())
}
