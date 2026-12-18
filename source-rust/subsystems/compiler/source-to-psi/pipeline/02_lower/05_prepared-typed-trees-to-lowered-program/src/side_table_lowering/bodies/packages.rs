// Support for `bodies`: materializes existential package witnesses at record
// construction and opens each borrowed package subject once per machine so
// Stage 06 checks projections and calls against the same opening.
use super::*;
use crate::read::field_openings::FieldOpening;
use crate::source_state::package_openings::PackageOpeningHandle;
use semantic_vocabulary::StructuralTypeId;
use typed_trees::side_table::TypeKind;

impl BodyLowerer<'_, '_> {
    pub(super) fn package_receiver(&self, receiver: ExpressionHandle) -> bool {
        if self.context.package_schemas.is_empty() {
            return false;
        }
        let Some(mut row) = self
            .context
            .effective_expression_type(self.active_spec, receiver)
            .and_then(|ty| self.context.typed.type_pool.row(ty))
        else {
            return false;
        };
        if row.kind == TypeKind::Reference {
            let Some(inner) =
                TypeId::new(row.data_first).and_then(|ty| self.context.typed.type_pool.row(ty))
            else {
                return false;
            };
            row = inner;
        }
        row.kind == TypeKind::Data
            && self
                .context
                .record_for_symbol(row.data_first)
                .is_some_and(|record| {
                    self.context
                        .package_schemas
                        .iter()
                        .any(|schema| schema.record == record)
                })
    }

    pub(super) fn package_arguments(
        &mut self,
        record: StructuralTypeId,
        fields: &mut [(usize, Expression)],
        source: SourceOrigin,
    ) -> Checked<Vec<StructuralTypeId>> {
        let Some(schema) = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
        else {
            return Ok(Vec::new());
        };
        let invalid = || {
            crate::reject(
                self.machine_id,
                source,
                "conflicting generic arguments: package fields must agree on one concrete type per hidden binder",
            )
        };
        let binders = schema.witnesses.clone();
        let mut arguments = vec![None; binders.len()];
        for (field, value) in fields {
            let declared = self
                .context
                .records
                .get(record)
                .and_then(|row| row.fields().get(*field))
                .ok_or_else(invalid)?
                .value_type;
            let mut bind = |formal, actual| {
                if let Some(index) = binders.iter().position(|&binder| binder == formal)
                    && *arguments[index].get_or_insert(actual) != actual
                {
                    return Err(invalid());
                }
                Ok(())
            };
            match (declared, &value.kind) {
                (ValueType::Record(reference, ..), ExpressionKind::Borrow { place, .. }) => {
                    let StorageShape::Reference { referent, access } = self
                        .context
                        .records
                        .get(reference)
                        .ok_or_else(invalid)?
                        .shape
                    else {
                        continue;
                    };
                    if !binders.contains(&referent) {
                        continue;
                    }
                    let Some(ValueType::Record(actual, ..)) = place.result else {
                        return Err(invalid());
                    };
                    bind(referent, actual)?;
                    let concrete = self.context.intern_reference_record(
                        self.machine_id,
                        ValueType::record(actual),
                        access,
                    )?;
                    value.result = Some(ValueType::record(concrete));
                }
                (
                    ValueType::Scalar(ScalarType::Callable(expected), _),
                    ExpressionKind::MachineValue { contract, .. },
                ) => {
                    let contracts = &self.context.callables.contracts;
                    let formal = &contracts.get(expected).ok_or_else(invalid)?.signature;
                    let selected = &contracts.get(*contract).ok_or_else(invalid)?.signature;
                    for (parameter, argument) in formal.parameters.iter().zip(&selected.parameters)
                    {
                        if let (ValueType::Record(binder, ..), ValueType::Record(actual, ..)) =
                            (parameter, argument)
                        {
                            bind(*binder, *actual)?;
                        }
                    }
                }
                _ => {}
            }
        }
        arguments
            .into_iter()
            .map(|argument| argument.ok_or_else(invalid))
            .collect()
    }

    // A name denotes the same opaque record as a projection of this slot.
    // The symbol is allocated by resolution, so identical spellings in different
    // machines cannot share a witness.
    pub(super) fn bind_package_names(
        &mut self,
        slot: usize,
        reference: syntax_trees::types::TypeReferenceHandle,
        value: ValueType,
    ) -> Checked<()> {
        use syntax_trees::types::TypeReferenceNode;
        if !reference.is_valid() {
            return Ok(());
        }
        let types = &self.context.syntax.type_references;
        let mut node = types.type_reference(reference);
        if let TypeReferenceNode::Reference { referee, .. } = node {
            node = types.type_reference(*referee);
        }
        let TypeReferenceNode::Generic { arguments, .. } = node else {
            return Ok(());
        };
        let arguments = types.type_reference_handles(*arguments);
        if !arguments.iter().any(|&argument| {
            matches!(
                types.type_reference(argument),
                TypeReferenceNode::SomeOpening(_)
            )
        }) {
            return Ok(());
        }
        let machine_id = self.machine_id;
        let invalid = || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("package opening has no matching witness"),
            )
        };
        let ValueType::Record(record, ..) = value else {
            return Err(invalid());
        };
        let binders = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
            .ok_or_else(invalid)?
            .witnesses
            .clone();
        let opening = self.open_package(slot, &binders)?;
        let mut witnesses = opening.witnesses.iter();
        for &argument in arguments {
            if matches!(
                types.type_reference(argument),
                TypeReferenceNode::SomeOpening(_)
            ) {
                let symbol = self
                    .context
                    .resolved
                    .type_symbol(self.context.dense_index, argument)
                    .ok_or_else(invalid)?;
                self.context
                    .bind_symbol_record(symbol.raw(), *witnesses.next().ok_or_else(invalid)?);
            }
        }
        Ok(())
    }

    fn open_package(&mut self, slot: usize, binders: &[StructuralTypeId]) -> Checked<FieldOpening> {
        let invalid = || {
            refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Expression("invalid package opening"),
            )
        };
        let opening = if let Some((_, opening)) = self
            .scope
            .openings
            .iter()
            .find(|(subject, _)| *subject == slot)
        {
            opening.clone()
        } else {
            let mut witnesses = Vec::with_capacity(binders.len());
            for &binder in binders {
                let mut fresh = self
                    .context
                    .records
                    .get(binder)
                    .ok_or_else(invalid)?
                    .clone();
                fresh.identity = format!("{}@{}:{}", fresh.identity, self.machine_id.get(), slot);
                witnesses.push(self.context.records.push(fresh));
                self.context.record_metadata.push(
                    self.context
                        .record_metadata
                        .get(binder)
                        .ok_or_else(invalid)?
                        .clone(),
                );
            }
            let number = u32::try_from(self.scope.openings.len()).map_err(|_| invalid())?;
            let opening = FieldOpening {
                opening: PackageOpeningHandle::from_parts(number, 1),
                witnesses,
            };
            self.scope.openings.push((slot, opening.clone()));
            opening
        };
        Ok(opening)
    }

    pub(super) fn opened_field(
        &mut self,
        record: StructuralTypeId,
        base: &Expression,
        stored: ValueType,
        source: SourceOrigin,
    ) -> Checked<ValueType> {
        let Some(schema) = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
        else {
            return Ok(stored);
        };
        let binders = schema.witnesses.clone();
        let machine_id = self.machine_id;
        let invalid = || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Expression("package projection requires a stable opening"),
            )
        };
        let ExpressionKind::Slot(slot) = base.kind else {
            return Err(invalid());
        };
        let opening = self.open_package(slot, &binders)?;
        let substitute = |formal| {
            binders
                .iter()
                .position(|&binder| binder == formal)
                .map(|position| opening.witnesses[position])
        };
        let opened = match stored {
            ValueType::Record(reference, ..) => {
                let StorageShape::Reference { referent, access } = self
                    .context
                    .records
                    .get(reference)
                    .ok_or_else(invalid)?
                    .shape
                else {
                    return Ok(stored);
                };
                let Some(actual) = substitute(referent) else {
                    return Ok(stored);
                };
                ValueType::record(self.context.intern_reference_record(
                    self.machine_id,
                    ValueType::record(actual),
                    access,
                )?)
            }
            ValueType::Scalar(ScalarType::Callable(contract), qualification) => {
                let original = self
                    .context
                    .callables
                    .contracts
                    .get(contract)
                    .ok_or_else(invalid)?;
                let mut signature = original.signature.clone();
                let mut changed = false;
                for parameter in &mut signature.parameters {
                    if let ValueType::Record(formal, ..) = parameter
                        && let Some(actual) = substitute(*formal)
                    {
                        *formal = actual;
                        changed = true;
                    }
                }
                if !changed {
                    return Ok(stored);
                }
                let selected = self.context.intern_callable_contract(
                    format!("opening#{}:{slot}:{contract:?}", self.machine_id.get()),
                    signature,
                    original.requires_origins.clone(),
                    original.envelope.invocations.clone(),
                );
                ValueType::Scalar(ScalarType::Callable(selected), qualification)
            }
            _ => return Ok(stored),
        };
        if !self
            .context
            .field_openings
            .record_projection(self.machine_id, source, opening)
        {
            return Err(invalid());
        }
        Ok(opened)
    }
}
