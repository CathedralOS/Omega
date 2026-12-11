//! Checks that every field of an existential package uses the same hidden
//! types before lowering chooses a physical layout.
use crate::publication::identity;
use crate::source_state::TypedTrees;
use crate::source_state::data::{DataDefinition, DataMember};
use crate::source_state::expression::{PackageFieldType, TableStructLiteral};
use crate::source_state::type_identity::TypeIdentityRequest;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

#[derive(Debug)]
pub(in crate::read) struct PackageFields<'a>(Vec<&'a PackageFieldType>);

impl PackageFields<'_> {
    pub(in crate::read) fn get(&self, symbol: &SymbolHandle) -> Option<&TypeReferenceHandle> {
        self.0
            .binary_search_by_key(&symbol_key(*symbol), |field| symbol_key(field.symbol))
            .ok()
            .map(|index| &self.0[index].ty)
    }
}

pub(in crate::read) fn check_construction<'a>(
    typed: &TypedTrees,
    machine: MachineId,
    data: &DataDefinition,
    literal: &'a TableStructLiteral,
) -> Checked<Option<PackageFields<'a>>> {
    let invalid = |reason| identity(machine, reason);
    if data.package_parameters.is_empty() {
        return if literal.package.is_none() {
            Ok(None)
        } else {
            Err(invalid("ordinary record literal retains package witnesses"))
        };
    }
    let package = literal
        .package
        .as_deref()
        .ok_or_else(|| invalid("package literal has no construction evidence"))?;
    let types = &typed.type_reference_table;
    let binders = typed
        .data_type_parameters
        .span(data.package_parameters)
        .ok_or_else(|| invalid("package declaration has stale hidden binders"))?;
    if package.witnesses.len() != binders.len() {
        return Err(invalid(
            "package witness count differs from the declaration",
        ));
    }
    let mut substitutions = if !data.type_parameters.is_empty() {
        let public = literal.application_type;
        if !types.contains_type_reference(public) {
            return Err(invalid("package literal has no public type application"));
        }
        let TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            ..
        } = types.type_reference(public)
        else {
            return Err(invalid("package literal omits visible type arguments"));
        };
        let parameters = typed
            .data_type_parameters
            .span(data.type_parameters)
            .ok_or_else(|| invalid("package declaration has stale visible binders"))?;
        let visible = types.type_reference_handles(*arguments);
        if *base_symbol != data.symbol || parameters.len() != visible.len() {
            return Err(invalid(
                "package literal has another public type application",
            ));
        }
        let mut substitutions = Vec::with_capacity(parameters.len() + binders.len());
        substitutions.extend(
            parameters
                .iter()
                .zip(visible)
                .map(|(p, &ty)| (p.symbol, ty)),
        );
        substitutions
    } else {
        Vec::with_capacity(binders.len())
    };
    substitutions.extend(
        binders
            .iter()
            .zip(&package.witnesses)
            .map(|(p, &ty)| (p.symbol, ty)),
    );
    if substitutions.iter().any(|(binder, ty)| {
        !typed.symbols.symbols().nodes().is_valid(*binder)
            || !types.contains_type_reference(*ty)
            || !typed.normalized_type_identity(*ty).is_valid()
    }) {
        return Err(invalid(
            "package construction has an unresolved type argument",
        ));
    }
    if package
        .witnesses
        .iter()
        .any(|&witness| typed.package_witness_is_unsized(witness))
    {
        return Err(invalid("package construction has an unsized witness"));
    }
    let members = typed
        .data_members
        .span(data.members)
        .ok_or_else(|| invalid("package declaration has a stale field roster"))?;
    if package.fields.len() != members.len() {
        return Err(invalid(
            "package construction has missing, repeated or extra field types",
        ));
    }
    let mut rows: Vec<_> = package.fields.iter().collect();
    if rows.len() > 1 {
        rows.sort_unstable_by_key(|field| symbol_key(field.symbol));
        if rows.windows(2).any(|pair| pair[0].symbol == pair[1].symbol) {
            return Err(invalid(
                "package construction has missing, repeated or extra field types",
            ));
        }
    }
    let fields = PackageFields(rows);
    for member in members {
        let DataMember::Field(field) = member else {
            return Err(invalid("package literal requires a record declaration"));
        };
        let Some(&concrete) = fields.get(&field.symbol) else {
            return Err(invalid(
                "package construction supplies a field from another declaration",
            ));
        };
        if !types.contains_type_reference(field.type_reference)
            || !types.contains_type_reference(concrete)
        {
            return Err(invalid("package construction has a stale field type"));
        }
        let expected = typed.type_identity_with_simultaneous_substitutions(TypeIdentityRequest {
            substitutions: &substitutions,
            ..TypeIdentityRequest::ordinary(field.type_reference)
        });
        if !expected.is_valid() || expected != typed.normalized_type_identity(concrete) {
            return Err(invalid(
                "package field type differs from its witness substitution",
            ));
        }
    }
    Ok(Some(fields))
}

impl crate::read::Program<'_> {
    /// Verifies that a concrete initializer's storage matches the public field
    /// lifetimes after checking the hidden-type substitution.
    pub(in crate::read) fn package_field_storage_agrees(
        &self,
        package: SymbolHandle,
        witnesses: &[semantic_vocabulary::StructuralTypeId],
        storage: crate::body::ValueType,
        concrete: crate::body::ValueType,
    ) -> bool {
        use crate::body::{StorageShape, ValueType};
        use semantic_vocabulary::ScalarType;
        match (storage, concrete) {
            (
                ValueType::Scalar(ScalarType::Callable(_), public),
                ValueType::Scalar(ScalarType::Callable(_), actual),
            ) => public == actual,
            (ValueType::Record(public, pq, pr), ValueType::Record(actual, aq, ar)) if pq == aq => {
                if pr == ar {
                    return true;
                }
                // @'a S exposes 'a; extra regions belong to the concrete type chosen for S
                // and can only be hidden by that binder and matching concrete type.
                let reference = |row| match self.records.get(row)?.shape {
                    StorageShape::Reference { referent, access } => Some((referent, access)),
                    _ => None,
                };
                let Some(data) = self.data_declaration(package) else {
                    return false;
                };
                let binders = self
                    .typed
                    .data_type_parameters
                    .span_or_empty(data.package_parameters);
                if !matches!((self.region_tuple(pr), self.region_tuple(ar)),
                    ([outer], [actual_outer, ..]) if outer == actual_outer)
                {
                    return false;
                }
                let same_witness_borrow = |actual, public| {
                    let (Some((witness, actual_access)), Some((hidden, public_access))) =
                        (reference(actual), reference(public))
                    else {
                        return false;
                    };
                    actual_access == public_access
                        && binders.iter().zip(witnesses).any(|(parameter, chosen)| {
                            *chosen == witness
                                && self
                                    .witness_index(parameter.symbol)
                                    .is_ok_and(|index| self.package_witnesses[index].1 == hidden)
                        })
                };
                self.array_storage_matches_by(actual, public, |_, _| false, same_witness_borrow)
            }
            _ => false,
        }
    }

    pub(in crate::read) fn witness_index(&self, symbol: SymbolHandle) -> Result<usize, usize> {
        self.package_witnesses
            .binary_search_by_key(&symbol_key(symbol), |(binder, _)| symbol_key(*binder))
    }

    /// Returns true if `symbol` is a package hidden type parameter or opened
    /// witness, even when used only as an index in an ownership domain.
    pub(in crate::read) fn is_package_witness_symbol(&self, symbol: SymbolHandle) -> bool {
        let typed = self.typed;
        if !typed.symbols.symbols().nodes().is_valid(symbol) {
            return false;
        }
        let node = typed.symbols.get(symbol);
        if node.kind != symbols::SymbolKind::TypeParameter {
            return false;
        }
        let types = &typed.type_reference_table;
        let owner = node.parent;
        let declared = owner.is_valid()
            && typed
                .unique_data_definition_by_symbol(owner)
                .is_some_and(|data| {
                    typed
                        .data_type_parameters
                        .span_or_empty(data.package_parameters)
                        .iter()
                        .any(|parameter| parameter.symbol == symbol)
                });
        let opened = || {
            typed.package_openings.iter().any(|(_, opening)| {
                opening.witnesses.iter().any(|(_, ty)| {
                    types.contains_type_reference(*ty)
                        && types.type_reference(*ty).as_named_symbol() == Some(symbol)
                })
            })
        };
        declared || opened()
    }

    /// Interns an opaque record row for a hidden binder or opened witness.
    /// Each gets a distinct nominal type with no readable fields; only
    /// references to it have known layout.
    pub(in crate::read) fn package_witness_type(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
    ) -> Checked<Option<crate::body::ValueType>> {
        use crate::body::{RecordType, StorageShape, ValueType};
        use crate::read::places::RecordSource;
        let typed = self.typed;
        let types = &typed.type_reference_table;
        if !types.contains_type_reference(reference) {
            return Ok(None);
        }
        let Some(symbol) = types.type_reference(reference).as_named_symbol() else {
            return Ok(None);
        };
        let slot = match self.witness_index(symbol) {
            Ok(index) => return Ok(Some(ValueType::record(self.package_witnesses[index].1))),
            Err(slot) => slot,
        };
        if !self.is_package_witness_symbol(symbol) {
            return Ok(None);
        }
        let owner = typed.symbols.get(symbol).parent;
        let identity = typed.package_qualified_type_identity_text(reference);
        if identity.is_empty() {
            return Err(crate::publication::identity(
                machine,
                "package witness lacks its nominal identity",
            ));
        }
        let source = RecordSource {
            declaration: symbol,
            constant_input_owner: None,
            cleanup: None,
            application: Some(crate::source_state::SourceTypeApplication {
                reference,
                substitutions: Vec::new(),
                scope: Default::default(),
            }),
            region_owner: owner,
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        };
        let row = self.push_record_row(
            RecordType {
                identity,
                multiplicity: terminal_psi::StructuralMultiplicity::Linear,
                cleanup: None,
                shape: StorageShape::Opaque,
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            source,
        );
        self.package_witnesses.insert(slot, (symbol, row));
        Ok(Some(ValueType::record(row)))
    }

    pub(in crate::read) fn retain_package_schema(
        &mut self,
        machine: MachineId,
        record: semantic_vocabulary::StructuralTypeId,
        data: &DataDefinition,
    ) -> Checked<()> {
        if data.package_parameters.is_empty() {
            return Ok(());
        }
        let typed = self.typed;
        let parameters = typed
            .data_type_parameters
            .span(data.package_parameters)
            .ok_or_else(|| identity(machine, "package schema lost its binder roster"))?;
        let types = &typed.type_reference_table;
        let mut witnesses = Vec::with_capacity(parameters.len());
        for parameter in parameters {
            let missing = || identity(machine, "package schema lost its declared witness");
            if !typed.symbols.symbols().nodes().is_valid(parameter.symbol)
                || typed.symbols.get(parameter.symbol).parent != data.symbol
            {
                return Err(missing());
            }
            let reference = types
                .find_named_type_reference(parameter.symbol)
                .ok_or_else(missing)?;
            // Ensure S has an opaque row even when used only as an index
            // (such as Resident<P, S>), where reading the field never created one.
            let Some(crate::body::ValueType::Record(witness, ..)) =
                self.package_witness_type(machine, reference)?
            else {
                return Err(missing());
            };
            witnesses.push(witness);
        }
        self.package_schemas
            .push(terminal_psi::TerminalPackageSchema { record, witnesses });
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::data::{DataField, TypeParameter};
    use crate::source_state::expression::{PackageConstruction, PackageFieldType};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    // Stage 03 chose the hidden type. Corrupt one field type in the handoff
    // while keeping the hidden type and owner unchanged.
    #[test]
    fn two_readers_keep_their_own_state_and_read_types() {
        let mut symbols = SymbolTableBuilder::with_sources(None);
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let [reader, read, file, socket] = SymbolTableBuilder::child_handles(
            symbols.insert_children(
                root,
                ["Reader", "Read", "File", "Socket"]
                    .map(|name| (SymbolKind::Data, SymbolNameRef::Static(name))),
            ),
        )
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
        let [witness, state, callback] =
            SymbolTableBuilder::child_handles(symbols.insert_children(
                reader,
                [
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("S")),
                    (SymbolKind::Field, SymbolNameRef::Static("state")),
                    (SymbolKind::Field, SymbolNameRef::Static("read")),
                ],
            ))
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let types = &mut typed.type_reference_table;
        let [s, file, socket] =
            [(witness, "S"), (file, "File"), (socket, "Socket")].map(|(symbol, name)| {
                types.insert(TypeReferenceNode::Named {
                    symbol,
                    name: name.into(),
                })
            });
        let [abstract_fields, file_fields, socket_fields] = [s, file, socket].map(|ty| {
            let reference = types.insert(TypeReferenceNode::Reference {
                referee: ty,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });
            let arguments = types.insert_type_reference_handles([ty]);
            let operation = types.insert(TypeReferenceNode::Generic {
                base_symbol: read,
                base_name: "Read".into(),
                lifetime_arguments: vec![],
                arguments,
            });
            [reference, operation]
        });
        let [state_type, read_type] = abstract_fields;
        let package_parameters = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: witness,
            name: "S".into(),
            ..Default::default()
        }]);
        let members = typed.data_members.insert_many(
            [(state, "state", state_type), (callback, "read", read_type)].map(
                |(symbol, name, type_reference)| {
                    DataMember::Field(DataField {
                        symbol,
                        name: name.into(),
                        type_reference,
                        ..Default::default()
                    })
                },
            ),
        );
        let data = DataDefinition {
            symbol: reader,
            package_parameters,
            members,
            ..Default::default()
        };
        let literal = |ty, [reference, operation]: [TypeReferenceHandle; 2]| TableStructLiteral {
            type_symbol: reader,
            package: Some(Box::new(PackageConstruction {
                witnesses: vec![ty],
                fields: vec![
                    PackageFieldType {
                        symbol: callback,
                        ty: operation,
                    },
                    PackageFieldType {
                        symbol: state,
                        ty: reference,
                    },
                ],
            })),
            ..Default::default()
        };
        let machine = MachineId::new(1).unwrap();
        for (witness, fields) in [(file, file_fields), (socket, socket_fields)] {
            check_construction(&typed, machine, &data, &literal(witness, fields)).unwrap();
        }
        for (replacement, expected) in [
            (callback, "repeated"),
            (
                SymbolHandle::from_parts(state.arena_index(), state.generation() + 1),
                "field from another declaration",
            ),
        ] {
            let mut changed = literal(file, file_fields);
            changed.package.as_mut().unwrap().fields[1].symbol = replacement;
            let error = check_construction(&typed, machine, &data, &changed).unwrap_err();
            assert_eq!(
                error.reason,
                terminal_check_tables::RefusalReason::ForeignIdentity
            );
            assert!(error.detail.contains(expected), "{error:?}");
        }
        for fields in [
            [file_fields[0], socket_fields[1]],
            [socket_fields[0], file_fields[1]],
        ] {
            let error =
                check_construction(&typed, machine, &data, &literal(file, fields)).unwrap_err();
            assert_eq!(
                error.reason,
                terminal_check_tables::RefusalReason::ForeignIdentity
            );
            assert!(error.detail.contains("witness substitution"), "{error:?}");
        }
    }
}
