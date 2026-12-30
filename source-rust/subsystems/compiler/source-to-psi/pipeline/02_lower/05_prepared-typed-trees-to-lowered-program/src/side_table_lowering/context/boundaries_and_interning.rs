// Boundary registration, reflection schema emission, structural/callable interning, and call-target resolution for `SideTableContext`.

use super::*;

#[cfg(test)]
#[test]
fn callable_names_follow_finalized_rows_and_skip_taken_suffixes() {
    use crate::side_table_lowering::test_inputs::SideTableBundle;
    let syntax = SyntaxTrees::new(source_text::SourceId(1));
    let bundle = SideTableBundle::new(&syntax, 1);
    let mut context = bundle.context(&syntax);
    let first = context.allocate_boundary("read", Signature::unread(), BoundaryOrigin::Other);
    context.set_boundary_requires(first, [std::sync::Arc::from("value")], Vec::new());
    let renamed =
        context.allocate_boundary("temporary", Signature::unread(), BoundaryOrigin::Other);
    context
        .boundaries
        .rows
        .get_mut(renamed)
        .unwrap()
        .declaration
        .callable = std::sync::Arc::from("read#3");
    let next = context.allocate_boundary("read", Signature::unread(), BoundaryOrigin::Other);
    assert_eq!(context.boundary_for_name("read#4"), Some(next));
    let reusable =
        context.allocate_boundary("temporary", Signature::unread(), BoundaryOrigin::Other);
    assert_eq!(context.boundary_for_name("temporary"), Some(reusable));
    assert_eq!(context.boundary_requires_for(first).unwrap().len(), 1);
}

impl<'a> SideTableContext<'a> {
    pub(crate) fn register_boundary(
        &mut self,
        symbol_id: u32,
        application_id: Option<u32>,
        name: String,
        signature: Signature,
        origin: BoundaryOrigin,
    ) -> BoundaryMachineId {
        let boundary_id = self.allocate_boundary(&name, signature, origin);
        if Self::is_ordinary_symbol(symbol_id) {
            self.symbol_to_boundary.insert(symbol_id, boundary_id);
        }
        if let Some(app_id) = application_id
            && !self.application_to_boundary.contains_key(app_id)
        {
            self.application_to_boundary.insert(app_id, boundary_id);
        }
        if let Some(member) = SymbolId::new(symbol_id)
            && let Some(overload) = self.resolved.machine_overload(member)
        {
            self.boundary_groups.push((boundary_id, overload.group));
            if !self.boundary_group_by_id.contains_key(boundary_id.get()) {
                self.boundary_group_by_id
                    .insert(boundary_id.get(), overload.group);
            }
        }
        boundary_id
    }

    // The boundary metadata table is snapshotted with the declarations.
    // Plain keys are one-based row IDs (bounded by the allocation's isize
    // byte limit). Key zero holds the indexed prefix. High-bit keys point
    // to callable rows, with exact string checks on hash collisions.
    fn callable_slot(&self, name: &str) -> (u64, bool) {
        const NAME: u64 = 1 << 63;
        let mut key = NAME | fnv1a_hash_bytes(name.as_bytes());
        while let Some(&(low, high)) = self.boundary_requires_ranges.get(key) {
            let raw = u64::from(low) | (u64::from(high) << 32);
            let id = BoundaryMachineId::new(raw).expect("indexed boundary id");
            let row = self.boundaries.rows.get(id).expect("indexed boundary row");
            if row.declaration.callable.as_ref() == name {
                return (key, true);
            }
            key = NAME | key.wrapping_add(1);
        }
        (key, false)
    }

    fn index_boundary_callables(&mut self) {
        // The specialization pass may suffix the just-allocated row. Index
        // only finalized names, including rows appended by other interners.
        let mut indexed = self
            .boundary_requires_ranges
            .get(0)
            .map_or(0, |&(low, high)| u64::from(low) | (u64::from(high) << 32));
        let count = self.boundaries.rows.len() as u64;
        while indexed < count {
            indexed += 1;
            let id = BoundaryMachineId::new(indexed).expect("one-based boundary id");
            let row = self.boundaries.rows.get(id).expect("dense boundary row");
            let (key, found) = self.callable_slot(&row.declaration.callable);
            if !found {
                self.boundary_requires_ranges
                    .insert(key, (indexed as u32, (indexed >> 32) as u32));
            }
        }
        self.boundary_requires_ranges
            .insert(0, (count as u32, (count >> 32) as u32));
    }

    pub(in super::super) fn allocate_boundary(
        &mut self,
        name: &str,
        signature: Signature,
        origin: BoundaryOrigin,
    ) -> BoundaryMachineId {
        let suspends = signature.operational.suspension.unwrap_or(false);
        let blocks = signature.operational.blocking.unwrap_or(false);
        let envelope = SourceEnvelope {
            service_reach: Vec::new(),
            invocations: Vec::new(),
            suspends,
            blocks,
            termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
        };
        // Result-dispatched overloads have the same lookup name and carrier.
        // Keep the arithmetic policy in the callable identity on the wire.
        let mut declaration = BoundaryDeclarationSource::for_side_table_boundary(name, &signature);
        declaration.origin = origin;
        if let Some(policy) = signature
            .result
            .and_then(|result| result.qualification().policy)
        {
            declaration.callable = std::sync::Arc::from(format!("{name} in {policy:?}"));
        }
        self.index_boundary_callables();
        let disambiguated_base = if self.callable_slot(&declaration.callable).1 {
            let base = std::sync::Arc::clone(&declaration.callable);
            let mut suffix = self.boundaries.rows.len() + 1;
            loop {
                let candidate = format!("{base}#{suffix}");
                if !self.callable_slot(&candidate).1 {
                    declaration.callable = std::sync::Arc::from(candidate);
                    break;
                }
                suffix += 1;
            }
            Some(base)
        } else {
            None
        };
        let boundary_id = self.boundaries.rows.push(BoundarySource {
            source: symbols::SymbolHandle::invalid(),
            kind: BoundaryRequirementKind::Machine,
            signature,
            envelope,
            completion: BoundaryCompletion::NormalReturn,
            owning_service: None,
            service_reach_is_installation_bound: false,
            declaration,
            accessor: None,
            result_lifetime_inputs: None,
            returns_stored_element: false,
            execution: None,
        });
        if let Some(base) = disambiguated_base {
            self.disambiguated_boundaries.push((boundary_id, base));
        }
        boundary_id
    }

    // An inherited body's lexical author is the trait, even when a
    // conformance in another module selects the default.
    pub(super) fn reflection_caller_source_id(
        &self,
        source: MachineSource,
    ) -> Option<source_text::SourceId> {
        match source {
            MachineSource::Item(_) | MachineSource::TraitDefault { .. } => {
                Some(self.machine_decl(source)?.name.source_span().source_id)
            }
            MachineSource::ConformanceMember {
                conformance_item, ..
            } => {
                let Item::Conformance(conformance) = self.syntax.items.item(conformance_item)
                else {
                    return None;
                };
                Some(conformance.trait_name.source_span().source_id)
            }
        }
    }

    /// Use one graph for schema, collection and member queries so identities,
    /// declaration positions and the source revision cannot drift.
    pub(crate) fn reflect_graph(
        &self,
        caller_source: MachineSource,
        data_def: &syntax_trees::item::DataDefinition,
        arguments: &[String],
    ) -> Option<schema_reflection::SemanticSchemaGraph> {
        use schema_reflection::{
            CaseDescription, DeclarationDescription, FieldDescription, SchemaNode,
            SchemaNodeHandle, SchemaQueryAuthority, SchemaShape, SemanticSchemaGraph,
            TypeParameterDescription,
        };
        let parameters = self.syntax.items.type_parameters(data_def.type_parameters);
        if parameters.len() != arguments.len() {
            return None;
        }
        let qualify = |reference| {
            let name = self.format_schema_type_reference(reference);
            parameters
                .iter()
                .zip(arguments)
                .find(|(parameter, _)| parameter.name.as_str(self.syntax) == name)
                .map_or(name, |(_, argument)| argument.clone())
        };
        let caller_source_id = self.reflection_caller_source_id(caller_source);
        let data_source_id = data_def.name.source_span().source_id;
        let data_name: std::sync::Arc<str> = data_def.name.as_str(self.syntax).into();
        let owner_identity: std::sync::Arc<str> =
            format!("source:{data_source_id:?}::data::{data_name}").into();
        let requester_identity: std::sync::Arc<str> = caller_source_id
            .map(|sid| format!("source:{sid:?}").into())
            .unwrap_or_else(|| "source:0".into());
        let authority = if caller_source_id == Some(data_source_id) {
            SchemaQueryAuthority::OwningScope { requester_identity }
        } else {
            SchemaQueryAuthority::ForeignScope { requester_identity }
        };

        // Node index 0 is always `SchemaNode::Invalid`; index 1 is the root Declaration.
        let mut nodes: Vec<SchemaNode> = Vec::new();
        nodes.push(SchemaNode::Invalid);
        let root_handle = SchemaNodeHandle::from_index(1);
        nodes.push(SchemaNode::Invalid); // Placeholder replaced with root Declaration below.

        let mut member_handles: Vec<SchemaNodeHandle> = Vec::new();
        let mut retired_identities: Vec<u64> = Vec::new();
        let mut has_fields = false;
        let mut has_cases = false;
        let mut field_position: u32 = 0;
        let mut case_position: u32 = 0;

        for member in self.syntax.items.data_members(data_def.members) {
            match member {
                syntax_trees::item::DataMember::Field(field) => {
                    has_fields = true;
                    let field_name: std::sync::Arc<str> = field.name.as_str(self.syntax).into();
                    let handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                    let qualified_type = qualify(field.type_reference).into();
                    nodes.push(SchemaNode::Field(FieldDescription {
                        member_identity: format!(
                            "{owner_identity}::field::{field_name}#{field_position}"
                        )
                        .into(),
                        name: field_name,
                        declaration_position: field_position,
                        stable_number: field.identity,
                        erased: field.relevance == language_core::BindingRelevance::Erased,
                        qualified_type,
                        nominal_references: Vec::new(),
                        owner_case: SchemaNodeHandle::INVALID,
                    }));
                    member_handles.push(handle);
                    field_position += 1;
                }
                syntax_trees::item::DataMember::Variant(variant) => {
                    has_cases = true;
                    let case_name: std::sync::Arc<str> = variant.name.as_str(self.syntax).into();
                    let case_handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                    let case_identity: std::sync::Arc<str> =
                        format!("{owner_identity}::case::{case_name}#{case_position}").into();
                    nodes.push(SchemaNode::Invalid); // Placeholder for Case node.
                    let mut payload_handles: Vec<SchemaNodeHandle> = Vec::new();
                    for (payload_index, payload_field) in self
                        .syntax
                        .items
                        .data_payload_fields(variant.payload)
                        .iter()
                        .enumerate()
                    {
                        let payload_name: std::sync::Arc<str> =
                            payload_field.name.as_str(self.syntax).into();
                        let payload_handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                        let qualified_type = qualify(payload_field.type_reference).into();
                        nodes.push(SchemaNode::Field(FieldDescription {
                            member_identity: format!(
                                "{case_identity}::payload::{payload_name}#{payload_index}"
                            )
                            .into(),
                            name: payload_name,
                            declaration_position: payload_index as u32,
                            stable_number: payload_field.identity,
                            erased: payload_field.relevance
                                == language_core::BindingRelevance::Erased,
                            qualified_type,
                            nominal_references: Vec::new(),
                            owner_case: case_handle,
                        }));
                        payload_handles.push(payload_handle);
                    }
                    nodes[case_handle.index()] = SchemaNode::Case(CaseDescription {
                        member_identity: case_identity,
                        name: case_name,
                        declaration_position: case_position,
                        stable_number: variant.identity,
                        payload_fields: payload_handles,
                        retired_payload_identities: variant.retired_payload_identities.clone(),
                    });
                    member_handles.push(case_handle);
                    case_position += 1;
                }
                syntax_trees::item::DataMember::Retired(number) => {
                    retired_identities.push(*number);
                }
            }
        }

        let shape = match (has_fields, has_cases) {
            (true, true) => SchemaShape::Mixed,
            (true, false) => SchemaShape::Record,
            (false, true) => SchemaShape::Sum,
            (false, false) => SchemaShape::Empty,
        };
        let supply: std::sync::Arc<str> = match data_def.supply_mode {
            language_core::DataSupplyMode::CheckedShape => "checked_shape",
            language_core::DataSupplyMode::BoundaryOpaque => "boundary_opaque",
        }
        .into();
        let multiplicity: std::sync::Arc<str> = match data_def.properties.multiplicity {
            language_core::Multiplicity::Unrestricted => "copy",
            language_core::Multiplicity::Affine => "affine",
            language_core::Multiplicity::Linear => "linear",
        }
        .into();
        let type_parameters: Vec<TypeParameterDescription> = self
            .syntax
            .items
            .type_parameters(data_def.type_parameters)
            .iter()
            .map(|param| TypeParameterDescription {
                name: param.name.as_str(self.syntax).into(),
                kind: match param.kind {
                    syntax_trees::item::TypeParameterKind::Type => "type",
                    syntax_trees::item::TypeParameterKind::Implementation => "implementation",
                    syntax_trees::item::TypeParameterKind::Const { .. } => "const",
                    syntax_trees::item::TypeParameterKind::Value { .. } => "value",
                    _ => "other",
                },
                type_identity: None,
                bounds: "".into(),
            })
            .collect();
        let lifetime_parameters: Vec<std::sync::Arc<str>> = data_def
            .lifetime_parameters
            .iter()
            .map(|ident| ident.as_str(self.syntax).into())
            .collect();

        nodes[root_handle.index()] = SchemaNode::Declaration(DeclarationDescription {
            owner_identity: std::sync::Arc::clone(&owner_identity),
            identity_is_hermetic: true,
            name: data_name,
            shape,
            supply,
            multiplicity,
            type_parameters,
            lifetime_parameters,
            application_identity: Some(if arguments.is_empty() {
                owner_identity
            } else {
                format!("{owner_identity}<{}>", arguments.join(",")).into()
            }),
            parameter_references: Vec::new(),
            members: member_handles,
            retired_identities,
        });

        let revision = source_provenance::source_content_digest(
            self.sources?.get(data_source_id)?.source.as_bytes(),
        );
        SemanticSchemaGraph::from_nodes(nodes, root_handle, authority, revision.to_vec()).ok()
    }

    pub(in super::super) fn primitive_graph(
        &self,
        atom: symbols::BuiltinTypeAtom,
    ) -> Option<schema_reflection::SemanticSchemaGraph> {
        use application_identity::type_identity::{compiler_type_identity, compiler_type_name};
        use schema_reflection::{
            DeclarationDescription, SchemaNode, SchemaNodeHandle, SchemaQueryAuthority,
            SchemaShape, SemanticSchemaGraph,
        };
        let identity = atom.identity();
        let owner_identity: std::sync::Arc<str> = compiler_type_name(&identity).into();
        let declaration = DeclarationDescription {
            owner_identity: std::sync::Arc::clone(&owner_identity),
            identity_is_hermetic: true,
            name: atom.symbol_name().as_ref().into(),
            shape: SchemaShape::Primitive(atom),
            supply: "".into(),
            multiplicity: "Copy".into(),
            type_parameters: Vec::new(),
            lifetime_parameters: Vec::new(),
            application_identity: Some(compiler_type_identity(&identity).into()),
            parameter_references: Vec::new(),
            members: Vec::new(),
            retired_identities: Vec::new(),
        };
        SemanticSchemaGraph::from_nodes(
            vec![SchemaNode::Invalid, SchemaNode::Declaration(declaration)],
            SchemaNodeHandle::from_index(1),
            SchemaQueryAuthority::ForeignScope {
                requester_identity: owner_identity,
            },
            Vec::new(),
        )
        .ok()
    }

    pub(in super::super) fn format_schema_type_reference(
        &self,
        type_ref: TypeReferenceHandle,
    ) -> String {
        symbol_resolved_trees::schema::format_schema_type_reference(self.syntax, type_ref)
    }

    pub(in super::super) fn bind_boundary_member(
        &mut self,
        member: SymbolId,
        boundary: BoundaryMachineId,
    ) {
        if Self::is_ordinary_symbol(member.raw()) {
            self.symbol_to_boundary.insert(member.raw(), boundary);
        }
    }

    pub(crate) fn boundary_for_symbol(&self, symbol_id: u32) -> Option<BoundaryMachineId> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_boundary.get(symbol_id).copied()
    }

    pub(crate) fn boundary_for_application(
        &self,
        application_id: u32,
    ) -> Option<BoundaryMachineId> {
        self.application_to_boundary
            .get(application_id)
            .copied()
            // Stage 04 also records the callee symbol for a bodyless machine.
            // A symbol's numeric value grants no access to a boundary row.
            .or_else(|| self.boundary_for_symbol(application_id))
    }

    #[cfg(test)]
    pub(crate) fn boundary_for_name(&self, name: &str) -> Option<BoundaryMachineId> {
        let mut matching = self
            .boundaries
            .rows
            .iter()
            .filter(|(_, row)| row.declaration.callable.as_ref() == name);
        let first = matching.next()?.0;
        matching.next().is_none().then_some(first)
    }
    pub(crate) fn select_boundary_overload(
        &self,
        current: BoundaryMachineId,
        expected_result: Option<ValueType>,
    ) -> BoundaryMachineId {
        expected_result
            .and_then(|expected| self.rebind_boundary_overload(current, expected))
            .unwrap_or(current)
    }
    pub(crate) fn rebind_boundary_overload(
        &self,
        current: BoundaryMachineId,
        target_result: ValueType,
    ) -> Option<BoundaryMachineId> {
        let row = self.boundaries.row(current)?;
        if row.signature.result == Some(target_result) {
            return Some(current);
        }
        let group = self.boundary_group_by_id.get(current.get()).copied()?;
        let mut siblings = self
            .boundary_groups
            .iter()
            .filter_map(|&(candidate, owner)| {
                if owner != group {
                    return None;
                }
                let sibling = self.boundaries.row(candidate)?;
                (sibling.signature.parameters == row.signature.parameters
                    && sibling.signature.result == Some(target_result))
                .then_some(candidate)
            });
        let selected = siblings.next()?;
        siblings.next().is_none().then_some(selected)
    }

    pub(crate) fn lookup_float_unary_boundary(
        &self,
        operation: language_core::float_operations::FloatDeclaration,
        format: IeeeFloatFormat,
    ) -> Option<BoundaryMachineId> {
        let float_type = ValueType::plain(ScalarType::IeeeFloat(format));
        let params = [float_type];
        self.lookup_float_operator_boundary(operation, &params, float_type)
    }

    pub(crate) fn lookup_float_binary_boundary(
        &self,
        operation: language_core::float_operations::FloatDeclaration,
        format: IeeeFloatFormat,
        is_comparison: bool,
    ) -> Option<BoundaryMachineId> {
        let float_type = ValueType::plain(ScalarType::IeeeFloat(format));
        let result_type = if is_comparison {
            ValueType::plain(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ))
        } else {
            float_type
        };
        let params = [float_type, float_type];
        self.lookup_float_operator_boundary(operation, &params, result_type)
    }

    pub(in super::super) fn lookup_float_operator_boundary(
        &self,
        operation: language_core::float_operations::FloatDeclaration,
        parameters: &[ValueType],
        result_type: ValueType,
    ) -> Option<BoundaryMachineId> {
        self.numeric_boundaries
            .iter()
            .find(|(id, candidate)| {
                *candidate == operation
                    && self.boundaries.row(*id).is_some_and(|row| {
                        row.signature.parameters.as_ref() == parameters
                            && row.signature.result == Some(result_type)
                    })
            })
            .map(|&(existing, _)| existing)
    }

    pub(crate) fn lookup_collection_view_record(
        &self,
        element: StructuralTypeId,
        qualification: Qualification,
        access: StructuralAccess,
    ) -> Option<StructuralTypeId> {
        let is_plain_u8 = qualification.is_none()
            && self.records.get(element).is_some_and(|rec| {
                matches!(
                    rec.shape,
                    StorageShape::PrimitiveScalar {
                        scalar_type: ScalarType::Integer(int_ty),
                        qualification: elem_qual,
                    } if elem_qual.is_none()
                        && int_ty.sign() == IntegerSign::Unsigned
                        && int_ty.bits() == Some(8)
                )
            });
        if is_plain_u8 && access == StructuralAccess::SharedBorrow {
            return self.shared_byte_view_record;
        }
        let target_shape = if is_plain_u8 {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(access),
            })
        } else {
            StorageShape::ElementView {
                element,
                qualification,
                access: Some(access),
            }
        };
        let multiplicity = match access {
            StructuralAccess::SharedBorrow => StructuralMultiplicity::Unrestricted,
            StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
            | StructuralAccess::Owned => StructuralMultiplicity::Affine,
        };
        let key = DerivedRecordKey::from_shape_and_multiplicity(&target_shape, multiplicity)?;
        self.derived_records.get(key)
    }

    pub(crate) fn lookup_unborrowed_slice_record(
        &self,
        element: StructuralTypeId,
        qualification: Qualification,
    ) -> Option<StructuralTypeId> {
        let multiplicity = self.element_multiplicity(element);
        self.derived_records.get(DerivedRecordKey::ElementView {
            element,
            qualification,
            access: None,
            multiplicity,
        })
    }

    pub(crate) fn lookup_fixed_array_record(
        &self,
        element: StructuralTypeId,
        qualification: Qualification,
        length: u64,
    ) -> Option<StructuralTypeId> {
        self.derived_records.get(DerivedRecordKey::FixedArray {
            element,
            qualification,
            length: ArrayExtent::Literal(length),
        })
    }

    pub(crate) fn lookup_bounded_owned_bytes_record(
        &self,
        capacity: u64,
    ) -> Option<StructuralTypeId> {
        self.derived_records
            .get(DerivedRecordKey::BoundedOwnedBytes { capacity })
    }

    pub(crate) fn lookup_reference_record(
        &self,
        machine_id: MachineId,
        referent: ValueType,
        access: StructuralAccess,
    ) -> Checked<Option<StructuralTypeId>> {
        let referent_record_id = match referent {
            ValueType::Record(record_id, _, _) => record_id,
            ValueType::Scalar(scalar_type, qual) => {
                let Some(id) = self.lookup_scalar_element_record(scalar_type, qual) else {
                    return Ok(None);
                };
                id
            }
            ValueType::Rigid(_) => {
                return Err(Unserved::Type("stored reference to rigid type").at_machine(machine_id));
            }
        };
        if self.records.get(referent_record_id).is_none() {
            return Err(Unserved::Type("missing stored reference referent").at_machine(machine_id));
        }
        let permission = match access {
            StructuralAccess::SharedBorrow => 0,
            StructuralAccess::MutableBorrow => 1,
            StructuralAccess::WriteOnlyBorrow => 2,
            StructuralAccess::Owned => 3,
        };
        Ok(self.reference_records[permission]
            .get(referent_record_id)
            .copied()
            .flatten())
    }

    pub(crate) fn lookup_callable_contract(
        &self,
        signature: &Signature,
        requires_origins: &[Option<usize>],
        invocations: &[crate::publication::reach::SourceInvocation],
    ) -> Option<CallableContractId> {
        self.callables
            .contracts
            .iter()
            .find(|(_, contract)| {
                contract.requirement.is_none()
                    && contract.signature == *signature
                    && contract.envelope.invocations.as_slice() == invocations
                    && contract.requires_origins.as_slice() == requires_origins
            })
            .map(|(existing_id, _)| existing_id)
    }

    pub(crate) fn lookup_machine_descriptor(
        &self,
        machine: MachineId,
        contract: CallableContractId,
    ) -> Option<MachineDescriptorId> {
        self.machine_to_descriptor
            .get((machine.get(), contract.get()))
            .copied()
    }

    pub(crate) fn intern_float_unary_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        format: IeeeFloatFormat,
    ) -> BoundaryMachineId {
        let float_type = ValueType::plain(ScalarType::IeeeFloat(format));
        self.intern_float_operator_boundary(operation, vec![float_type], float_type, Vec::new())
    }

    pub(crate) fn intern_float_binary_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        format: IeeeFloatFormat,
        is_comparison: bool,
    ) -> BoundaryMachineId {
        let float_type = ValueType::plain(ScalarType::IeeeFloat(format));
        let result_type = if is_comparison {
            ValueType::plain(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ))
        } else {
            float_type
        };
        self.intern_float_operator_boundary(
            operation,
            vec![float_type, float_type],
            result_type,
            Vec::new(),
        )
    }

    pub(in super::super) fn intern_float_operator_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        parameters: Vec<ValueType>,
        result_type: ValueType,
        requires: Vec<semantic_vocabulary::Proposition>,
    ) -> BoundaryMachineId {
        let name = operation.name;
        if let Some(&(existing, _)) = self.numeric_boundaries.iter().find(|(id, candidate)| {
            *candidate == operation
                && self.boundaries.row(*id).is_some_and(|row| {
                    row.signature.parameters.as_ref() == parameters.as_slice()
                        && row.signature.result == Some(result_type)
                })
        }) {
            return existing;
        }
        let signature = Signature {
            operational: OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters: std::sync::Arc::from(parameters),
            erased: std::sync::Arc::from([]),
            borrowed: std::sync::Arc::from([]),
            result: Some(result_type),
            membership_requires: std::sync::Arc::from([]),
            membership_ensures: std::sync::Arc::from([]),
            termination_premises: std::sync::Arc::from([]),
            content_ensures: std::sync::Arc::from([]),
            requires: std::sync::Arc::from(requires),
            ensures: std::sync::Arc::from([]),
            crashes: CrashCeiling::DeclaredNone,
            reaches: Ceiling::Authored(Vec::new()),
            invokes: Ceiling::Authored(Vec::new()),
            termination: Termination::Promised,
            ranking: None,
        };
        let envelope = SourceEnvelope {
            service_reach: Vec::new(),
            invocations: Vec::new(),
            suspends: false,
            blocks: false,
            termination: terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
        let mut declaration = BoundaryDeclarationSource::for_side_table_boundary(name, &signature);
        declaration.origin = BoundaryOrigin::FloatOperator;
        let boundary_id = self.boundaries.rows.push(BoundarySource {
            source: symbols::SymbolHandle::invalid(),
            kind: BoundaryRequirementKind::Machine,
            signature,
            envelope,
            completion: BoundaryCompletion::NormalReturn,
            owning_service: None,
            service_reach_is_installation_bound: false,
            declaration,
            accessor: None,
            result_lifetime_inputs: None,
            returns_stored_element: false,
            execution: None,
        });
        self.numeric_boundaries.push((boundary_id, operation));
        boundary_id
    }

    pub(crate) fn intern_collection_view_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
        access: StructuralAccess,
    ) -> StructuralTypeId {
        let is_plain_u8 = qualification.is_none()
            && self.records.get(element).is_some_and(|rec| {
                matches!(
                    rec.shape,
                    StorageShape::PrimitiveScalar {
                        scalar_type: ScalarType::Integer(int_ty),
                        qualification: elem_qual,
                    } if elem_qual.is_none()
                        && int_ty.sign() == IntegerSign::Unsigned
                        && int_ty.bits() == Some(8)
                )
            });
        // Shared `@[u8]` views and `str` share one canonical `BorrowedView` record so
        // byte slices and strings unify structurally without duplicating storage types.
        if is_plain_u8 && access == StructuralAccess::SharedBorrow {
            if let Some(shared_id) = self.shared_byte_view_record {
                return shared_id;
            }
            let id = self.push_derived_record(RecordType::structural(
                std::sync::Arc::from("str"),
                StructuralMultiplicity::Unrestricted,
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }),
            ));
            self.shared_byte_view_record = Some(id);
            return id;
        }
        let target_shape = if is_plain_u8 {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(access),
            })
        } else {
            StorageShape::ElementView {
                element,
                qualification,
                access: Some(access),
            }
        };
        let multiplicity = match access {
            StructuralAccess::SharedBorrow => StructuralMultiplicity::Unrestricted,
            StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
            | StructuralAccess::Owned => StructuralMultiplicity::Affine,
        };
        if let Some(key) =
            DerivedRecordKey::from_shape_and_multiplicity(&target_shape, multiplicity)
            && let Some(existing_id) = self.derived_records.get(key)
        {
            return existing_id;
        }
        let identity = if is_plain_u8 {
            format!("view#bytes#{access:?}")
        } else {
            format!(
                "view#{access:?}#{}{}",
                element.get(),
                self.qualification_identity_suffix(qualification),
            )
        };
        self.push_derived_record(RecordType::structural(
            std::sync::Arc::from(identity),
            multiplicity,
            target_shape,
        ))
    }

    pub(crate) fn intern_unborrowed_slice_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
    ) -> StructuralTypeId {
        let multiplicity = self.element_multiplicity(element);
        let shape = StorageShape::ElementView {
            element,
            qualification,
            access: None,
        };
        if let Some(existing_id) = self.derived_records.get(DerivedRecordKey::ElementView {
            element,
            qualification,
            access: None,
            multiplicity,
        }) {
            return existing_id;
        }
        let identity = format!(
            "slice#elem#{}{}#None#{multiplicity:?}",
            element.get(),
            self.qualification_identity_suffix(qualification),
        );
        self.push_derived_record(RecordType::structural(
            std::sync::Arc::from(identity),
            multiplicity,
            shape,
        ))
    }

    pub(crate) fn intern_fixed_array_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
        length: u64,
        multiplicity: StructuralMultiplicity,
    ) -> StructuralTypeId {
        self.intern_fixed_array_record_extent(
            element,
            qualification,
            ArrayExtent::Literal(length),
            multiplicity,
        )
    }

    pub(crate) fn intern_fixed_array_record_extent(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
        length: ArrayExtent,
        multiplicity: StructuralMultiplicity,
    ) -> StructuralTypeId {
        if let Some(existing_id) = self.derived_records.get(DerivedRecordKey::FixedArray {
            element,
            qualification,
            length,
        }) {
            return existing_id;
        }
        let len_label = match length {
            ArrayExtent::Literal(literal_length) => format!("{literal_length}"),
            ArrayExtent::Application(app) => format!("app#{}", app.get()),
            ArrayExtent::Parameter { .. } => "param".to_owned(),
        };
        let identity = format!(
            "[#{}{}; {len_label}]",
            element.get(),
            self.qualification_identity_suffix(qualification),
        );
        self.push_derived_record(RecordType::structural(
            std::sync::Arc::from(identity),
            multiplicity,
            StorageShape::FixedArray {
                element,
                qualification,
                length,
            },
        ))
    }

    pub(crate) fn intern_bounded_owned_bytes_record(&mut self, capacity: u64) -> StructuralTypeId {
        let target_shape =
            StorageShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity });
        if let Some(existing_id) = self
            .derived_records
            .get(DerivedRecordKey::BoundedOwnedBytes { capacity })
        {
            return existing_id;
        }
        self.push_derived_record(RecordType::structural(
            std::sync::Arc::from(format!("activation_backing#{capacity}")),
            StructuralMultiplicity::Affine,
            target_shape,
        ))
    }

    pub(crate) fn intern_reference_record(
        &mut self,
        machine_id: MachineId,
        referent: ValueType,
        access: StructuralAccess,
    ) -> Checked<StructuralTypeId> {
        let referent_record_id = match referent {
            ValueType::Record(record_id, _, _) => record_id,
            ValueType::Scalar(scalar_type, qual) => {
                self.intern_scalar_element_record(scalar_type, qual)
            }
            ValueType::Rigid(_) => {
                return Err(Unserved::Type("stored reference to rigid type").at_machine(machine_id));
            }
        };
        // Only this interner creates reference shapes. Keep each permission
        // distinct even when two permissions have the same multiplicity.
        let (permission, multiplicity) = match access {
            StructuralAccess::SharedBorrow => (0, StructuralMultiplicity::Unrestricted),
            StructuralAccess::MutableBorrow => (1, StructuralMultiplicity::Affine),
            StructuralAccess::WriteOnlyBorrow => (2, StructuralMultiplicity::Affine),
            StructuralAccess::Owned => (3, StructuralMultiplicity::Affine),
        };
        let descriptors = &mut self.reference_records[permission];
        while descriptors.get(referent_record_id).is_none()
            && descriptors.len() < self.records.len()
        {
            descriptors.push(None);
        }
        let descriptor = descriptors.get_mut(referent_record_id).ok_or_else(|| {
            Unserved::Type("missing stored reference referent").at_machine(machine_id)
        })?;
        if let Some(existing) = *descriptor {
            return Ok(existing);
        }
        let record_id = self.records.push(RecordType::structural(
            std::sync::Arc::from(format!("@{access:?}#{referent_record_id:?}")),
            multiplicity,
            StorageShape::Reference {
                referent: referent_record_id,
                access,
            },
        ));
        *descriptor = Some(record_id);
        self.record_metadata.push(LoweredRecordMetadata::default());
        Ok(record_id)
    }

    pub(crate) fn intern_callable_contract(
        &mut self,
        identity: String,
        signature: Signature,
        requires_origins: Vec<Option<usize>>,
        invocations: Vec<crate::publication::reach::SourceInvocation>,
    ) -> CallableContractId {
        if let Some((existing_id, existing)) =
            self.callables.contracts.iter_mut().find(|(_, contract)| {
                contract.requirement.is_none()
                    && contract.signature == signature
                    && contract.envelope.invocations == invocations
            })
        {
            // Equivalent signatures may group their authored clauses differently.
            // Only report source positions shared by every spelling of this contract.
            for (prior, incoming) in existing.requires_origins.iter_mut().zip(requires_origins) {
                if *prior != incoming {
                    *prior = None;
                }
            }
            return existing_id;
        }
        let [suspends, blocks] = signature.operational.published([false; 2]);
        let termination = match signature.termination {
            Termination::Silent => terminal_psi::TerminalCallableTermination::NotGuaranteed,
            Termination::Promised => terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
        self.callables.contracts.push(CallableContract {
            identity: std::sync::Arc::from(identity),
            requires_origins,
            requirement: None,
            signature,
            envelope: SourceEnvelope {
                service_reach: Vec::new(),
                invocations,
                suspends,
                blocks,
                termination,
            },
        })
    }

    pub(crate) fn intern_machine_descriptor(
        &mut self,
        machine: MachineId,
        contract: CallableContractId,
        application: String,
        requirement: Option<String>,
    ) -> MachineDescriptorId {
        if let Some(&existing) = self
            .machine_to_descriptor
            .get((machine.get(), contract.get()))
        {
            return existing;
        }
        let descriptor = self.callables.record_selection(MachineSelection {
            contract,
            machine,
            application: std::sync::Arc::from(application),
            conformance: None,
            requirement: requirement.map(std::sync::Arc::from),
        });
        let _ = self.callables.bind_machine_envelope(
            machine,
            SourceEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        );
        self.machine_to_descriptor
            .insert((machine.get(), contract.get()), descriptor);
        descriptor
    }

    pub(super) fn bind_type_callable_contract(
        &mut self,
        type_id: TypeId,
        contract_id: CallableContractId,
    ) {
        self.type_to_callable_contract
            .insert(type_id.raw(), contract_id);
    }

    pub(super) fn callable_contract_for_type(&self, type_id: TypeId) -> Option<CallableContractId> {
        self.type_to_callable_contract.get(type_id.raw()).copied()
    }

    /// Only a call resolved to the admitted declaration can use its primitive.
    /// In particular a same-named boundary must still demand its provider.
    pub(in super::super) fn core_observation(
        &self,
        machine: MachineId,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Checked<Option<symbol_resolved_trees::side_table::CoreObservation>> {
        let Some(symbol) = self.resolved.expression_symbol(self.dense_index, handle) else {
            return Ok(None);
        };
        let Some(operation) = self.resolved.core_observation(symbol) else {
            return Ok(None);
        };
        let acknowledgement = call.operational_acknowledgement;
        if call.receiver.is_valid()
            || !call.callee.is_valid()
            || self
                .resolved
                .expression_symbol(self.dense_index, call.callee)
                != Some(symbol)
            || self
                .dense_index
                .expression_slot(handle)
                .and_then(|slot| self.typed.call_target_for_expression(slot))
                .is_some_and(|target| target != symbol.raw())
            || (!call.machine_arguments.is_empty()
                && !matches!(
                    operation,
                    symbol_resolved_trees::side_table::CoreObservation::Collection(_)
                ))
            || !call.evidence_arguments.is_empty()
            || acknowledgement.suspend_modality.is_guaranteed()
            || acknowledgement.block_modality.is_guaranteed()
        {
            return Err(Unserved::Call("invalid sealed observation call").at_machine(machine));
        }
        Ok(Some(operation))
    }

    /// The sealed query has no waiting effects. Check the authored claim
    /// before replacing the call with a pure expression or proposition.
    pub(in super::super) fn cpu_feature_query(
        &self,
        machine: MachineId,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Checked<Option<language_core::cpu_features::CpuFeature>> {
        let Some(symbol_resolved_trees::side_table::CallRouteKind::CpuSupports(feature)) = self
            .resolved
            .call_route_for_expression(self.dense_index, handle)
            .map(|route| route.kind)
        else {
            return Ok(None);
        };
        let acknowledgement = call.operational_acknowledgement;
        if acknowledgement.suspend_modality.is_guaranteed()
            || acknowledgement.block_modality.is_guaranteed()
        {
            return Err(
                Unserved::Expression("CPU feature queries never suspend or block")
                    .at_machine(machine),
            );
        }
        Ok(Some(feature))
    }

    // Resolves a call expression to either a boundary or a lowered machine. We check
    // fixed targets first (constant initializers, explicit build requests, and Stage 04
    // closed per-specialization targets) before falling back to Stage 03's typed target,
    // expression symbols, and call-site boundary lookup so overload/specialization
    // selections cannot be overridden by a broader name lookup.
    pub(crate) fn resolve_call_target(
        &self,
        current_source: MachineSource,
        call_site_scope: BoundaryCallSiteScope,
        call_expression: ExpressionHandle,
        callee_expression: ExpressionHandle,
        expected_result: Option<ValueType>,
    ) -> Option<ResolvedSideTableCall> {
        let active_spec = call_site_scope.active_spec();
        // A constant can be used by many caller specializations. Its own
        // application is fixed and must not fall back to another instance.
        if let Some(slot) = self.dense_index.expression_slot(call_expression)
            && let Some(target) = self.prepared.initializer_target(slot)
        {
            return self
                .machine_for_spec(target)
                .map(ResolvedSideTableCall::Machine);
        }
        // Build authority requires the resolved member and the checked target
        // to agree. Keep it separate from qualified-name and overload lookup.
        if !self.build_requests.is_empty()
            && let Some(member) = self
                .resolved
                .expression_symbol(self.dense_index, call_expression)
            && let Some(&(boundary, _, _)) = self
                .build_requests
                .iter()
                .find(|(_, symbol, _)| *symbol == member)
        {
            let slot = self.dense_index.expression_slot(call_expression)?;
            return (self.typed.call_target_for_expression(slot) == Some(member.raw())
                && self.effective_expression_symbol(active_spec, call_expression) == Some(member)
                && matches!(
                    self.syntax.expressions.expression(call_expression),
                    syntax_trees::expression::ExpressionNode::Call(_)
                ))
            .then_some(ResolvedSideTableCall::Boundary(boundary));
        }
        if let Some(call_slot) = self.dense_index.expression_slot(call_expression)
            && let Some(spec_id) = active_spec
            && let Some(local_index) = self.prepared.local_expression_index(spec_id, call_slot)
            && let Some(closed_target) = self.prepared.closed_call_target(spec_id, local_index)
        {
            match closed_target {
                PreparedCallTarget::Boundary { application_id } => {
                    if let Some(boundary_id) = self.boundary_for_application(application_id) {
                        return Some(ResolvedSideTableCall::Boundary(
                            self.select_boundary_overload(boundary_id, expected_result),
                        ));
                    }
                }
                PreparedCallTarget::Selection { request_id } => {
                    if let Some(&resolved) = self.selection_to_call.get(request_id) {
                        return Some(resolved);
                    }
                }
                PreparedCallTarget::Missing
                | PreparedCallTarget::Machine { .. }
                | PreparedCallTarget::Provider { .. } => {}
            }
        }
        if !self
            .dense_index
            .expression_slot(call_expression)
            .and_then(|slot| {
                let spec_id = active_spec?;
                let local_index = self.prepared.local_expression_index(spec_id, slot)?;
                self.prepared.closed_call_target(spec_id, local_index)
            })
            .is_some_and(|target| matches!(target, PreparedCallTarget::Machine { .. }))
            && let Some(boundary_id) = self.boundary_for_call_site(call_site_scope, call_expression)
        {
            return Some(ResolvedSideTableCall::Boundary(boundary_id));
        }
        // Prefer Stage 03's exact resolved boundary symbol before name-based lookup so overloaded
        // boundaries (e.g. `I32::from_f64` for Exact vs Saturating vs Trapping) pick the exact
        // overload chosen by the type checker.
        if let Some(call_slot) = self.dense_index.expression_slot(call_expression)
            && let Some(target_symbol) = self.typed.call_target_for_expression(call_slot)
            && let Some(boundary_id) = self.boundary_for_symbol(target_symbol)
        {
            return Some(ResolvedSideTableCall::Boundary(
                self.select_boundary_overload(boundary_id, expected_result),
            ));
        }
        if let Some(symbol) = self
            .effective_expression_symbol(active_spec, call_expression)
            .or_else(|| {
                callee_expression
                    .is_valid()
                    .then(|| self.effective_expression_symbol(active_spec, callee_expression))
                    .flatten()
            })
            && let Some(boundary_id) = self.boundary_for_symbol(symbol.raw())
        {
            return Some(ResolvedSideTableCall::Boundary(
                self.select_boundary_overload(boundary_id, expected_result),
            ));
        }
        if let Some(machine_id) = self.resolve_call_machine(
            current_source,
            active_spec,
            call_expression,
            callee_expression,
        ) {
            return Some(ResolvedSideTableCall::Machine(machine_id));
        }
        if let Some(boundary_id) = self.boundary_for_call_site(call_site_scope, call_expression) {
            return Some(ResolvedSideTableCall::Boundary(boundary_id));
        }
        None
    }
}
