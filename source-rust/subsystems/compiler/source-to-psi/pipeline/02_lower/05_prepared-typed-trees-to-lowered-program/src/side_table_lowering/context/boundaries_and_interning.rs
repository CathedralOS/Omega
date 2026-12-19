// Boundary registration, reflection schema emission, structural/callable interning, and call-target resolution for `SideTableContext`.

use super::*;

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
        if let Some(slot_index) = self.ensure_symbol_slot(symbol_id) {
            self.symbol_to_boundary[slot_index] = Some(boundary_id);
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
            declaration.callable = format!("{name} in {policy:?}");
        }
        let disambiguated_base = if self
            .boundaries
            .rows
            .iter()
            .any(|(_, row)| row.declaration.callable == declaration.callable)
        {
            let base = declaration.callable.clone();
            let mut suffix = self.boundaries.rows.len() + 1;
            loop {
                let candidate = format!("{base}#{suffix}");
                if !self
                    .boundaries
                    .rows
                    .iter()
                    .any(|(_, row)| row.declaration.callable == candidate)
                {
                    declaration.callable = candidate;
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

    /// Enforce lexical author visibility for `|reflect|::schema::<T>()`:
    /// inspecting a private `data` declaration from a different source module
    /// than the lexical author of the `schema::<T>()` call must be refused
    /// (`wiki/spec/language/reflection.md#access-owner-and-delegation`).
    pub(crate) fn check_reflect_schema_visibility(
        &self,
        caller_machine_id: MachineId,
        caller_source: MachineSource,
        callee_machine_id: MachineId,
        origin: crate::SourceOrigin,
    ) -> terminal_check_tables::Checked<()> {
        let Some(callee_plan) = self
            .machine_plans
            .iter()
            .find(|plan| plan.machine_id == callee_machine_id)
        else {
            return Ok(());
        };
        let MachineSource::Item(callee_item) = callee_plan.source else {
            return Ok(());
        };
        let syntax_trees::item::Item::Machine(callee_decl) = self.syntax.items.item(callee_item)
        else {
            return Ok(());
        };
        if callee_decl.name.as_str(self.syntax) != "schema" {
            return Ok(());
        }
        let callee_source_id = callee_decl.name.source_span().source_id;
        let is_reflect_module = self.syntax.root_items().any(|item| {
            matches!(
                item,
                syntax_trees::item::Item::Data(def)
                    if def.name.source_span().source_id == callee_source_id
                        && def.name.as_str(self.syntax) == "TypeSchema"
            )
        });
        if !is_reflect_module {
            return Ok(());
        }
        let Some(spec_id) = callee_plan.spec_id else {
            return Ok(());
        };
        let type_args = self.prepared.specialization_type_args(spec_id);
        let Some(&raw_selected) = type_args.first() else {
            return Ok(());
        };
        let Some(selected_ty) = typed_trees::side_table::TypeId::new(raw_selected) else {
            return Ok(());
        };
        let carrier = self.typed.type_pool.peel_references(selected_ty);
        let Some(row) = self.typed.type_pool.row(carrier) else {
            return Ok(());
        };
        if !matches!(
            row.kind,
            typed_trees::side_table::TypeKind::Data
                | typed_trees::side_table::TypeKind::GenericInstance
        ) {
            return Ok(());
        }
        let Some(data_item) = self.item_for_symbol(row.data_first) else {
            return Ok(());
        };
        let syntax_trees::item::Item::Data(data_def) = self.syntax.items.item(data_item) else {
            return Ok(());
        };
        if data_def.is_public {
            return Ok(());
        }
        let caller_source_id = self.reflection_caller_source_id(caller_source);
        if Some(data_def.name.source_span().source_id) != caller_source_id {
            return Err(crate::reject(
                caller_machine_id,
                origin,
                "cannot reflect a private type outside its lexical author's scope",
            ));
        }
        Ok(())
    }

    #[inline]
    // Synthesizes the canonical `schema_reflection::SemanticSchemaGraph::runtime_image()`
    // bytes for a specialized `|reflect|::schema::<T>()` call.
    // @Cleanup: The callee-validation and `DataDefinition` lookup prefix mirrors
    // `check_reflect_schema_visibility` above; factoring a shared helper would keep
    // visibility and schema emission from drifting.
    pub(crate) fn build_reflect_schema_bytes(
        &self,
        caller_source: MachineSource,
        callee_machine_id: MachineId,
    ) -> Option<Vec<u8>> {
        use schema_reflection::{
            CaseDescription, DeclarationDescription, FieldDescription, SchemaNode,
            SchemaNodeHandle, SchemaQueryAuthority, SchemaShape, SemanticSchemaGraph,
            TypeParameterDescription,
        };
        let callee_plan = self
            .machine_plans
            .iter()
            .find(|plan| plan.machine_id == callee_machine_id)?;
        let MachineSource::Item(callee_item) = callee_plan.source else {
            return None;
        };
        let syntax_trees::item::Item::Machine(callee_decl) = self.syntax.items.item(callee_item)
        else {
            return None;
        };
        if callee_decl.name.as_str(self.syntax) != "schema" {
            return None;
        }
        let callee_source_id = callee_decl.name.source_span().source_id;
        let is_reflect_module = self.syntax.root_items().any(|item| {
            matches!(
                item,
                syntax_trees::item::Item::Data(def)
                    if def.name.source_span().source_id == callee_source_id
                        && def.name.as_str(self.syntax) == "TypeSchema"
            )
        });
        if !is_reflect_module {
            return None;
        }
        let spec_id = callee_plan.spec_id?;
        let type_args = self.prepared.specialization_type_args(spec_id);
        let &raw_selected = type_args.first()?;
        let selected_ty = typed_trees::side_table::TypeId::new(raw_selected)?;
        let carrier = self.typed.type_pool.peel_references(selected_ty);
        let row = self.typed.type_pool.row(carrier)?;
        if !matches!(
            row.kind,
            typed_trees::side_table::TypeKind::Data
                | typed_trees::side_table::TypeKind::GenericInstance
        ) {
            return None;
        }
        let data_item = self.item_for_symbol(row.data_first)?;
        let syntax_trees::item::Item::Data(data_def) = self.syntax.items.item(data_item) else {
            return None;
        };

        let caller_source_id = self.reflection_caller_source_id(caller_source);
        let data_source_id = data_def.name.source_span().source_id;
        let data_name = data_def.name.as_str(self.syntax).to_owned();
        let owner_identity = format!("source:{data_source_id:?}::data::{data_name}");
        let requester_identity = caller_source_id
            .map(|sid| format!("source:{sid:?}"))
            .unwrap_or_else(|| "source:0".to_owned());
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
                    let field_name = field.name.as_str(self.syntax).to_owned();
                    let handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                    let qualified_type = self.format_schema_type_reference(field.type_reference);
                    nodes.push(SchemaNode::Field(FieldDescription {
                        member_identity: format!(
                            "{owner_identity}::field::{field_name}#{field_position}"
                        ),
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
                    let case_name = variant.name.as_str(self.syntax).to_owned();
                    let case_handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                    let case_identity =
                        format!("{owner_identity}::case::{case_name}#{case_position}");
                    nodes.push(SchemaNode::Invalid); // Placeholder for Case node.
                    let mut payload_handles: Vec<SchemaNodeHandle> = Vec::new();
                    for (payload_index, payload_field) in self
                        .syntax
                        .items
                        .data_payload_fields(variant.payload)
                        .iter()
                        .enumerate()
                    {
                        let payload_name = payload_field.name.as_str(self.syntax).to_owned();
                        let payload_handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                        let qualified_type =
                            self.format_schema_type_reference(payload_field.type_reference);
                        nodes.push(SchemaNode::Field(FieldDescription {
                            member_identity: format!(
                                "{case_identity}::payload::{payload_name}#{payload_index}"
                            ),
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
        let supply = match data_def.supply_mode {
            language_core::DataSupplyMode::CheckedShape => "checked_shape",
            language_core::DataSupplyMode::BoundaryOpaque => "boundary_opaque",
        }
        .to_owned();
        let multiplicity = match data_def.properties.multiplicity {
            language_core::Multiplicity::Unrestricted => "copy",
            language_core::Multiplicity::Affine => "affine",
            language_core::Multiplicity::Linear => "linear",
        }
        .to_owned();
        let type_parameters: Vec<TypeParameterDescription> = self
            .syntax
            .items
            .type_parameters(data_def.type_parameters)
            .iter()
            .map(|param| TypeParameterDescription {
                name: param.name.as_str(self.syntax).to_owned(),
                kind: match param.kind {
                    syntax_trees::item::TypeParameterKind::Type => "type",
                    syntax_trees::item::TypeParameterKind::Implementation => "implementation",
                    syntax_trees::item::TypeParameterKind::Const { .. } => "const",
                    syntax_trees::item::TypeParameterKind::Value { .. } => "value",
                    _ => "other",
                },
                type_identity: None,
                bounds: String::new(),
            })
            .collect();
        let lifetime_parameters: Vec<String> = data_def
            .lifetime_parameters
            .iter()
            .map(|ident| ident.as_str(self.syntax).to_owned())
            .collect();

        nodes[root_handle.index()] = SchemaNode::Declaration(DeclarationDescription {
            owner_identity: owner_identity.clone(),
            identity_is_hermetic: true,
            name: data_name,
            shape,
            supply,
            multiplicity,
            type_parameters,
            lifetime_parameters,
            application_identity: Some(owner_identity),
            parameter_references: Vec::new(),
            members: member_handles,
            retired_identities,
        });

        let graph = SemanticSchemaGraph::from_nodes(
            nodes,
            root_handle,
            authority,
            b"side-table-v1".to_vec(),
        )
        .ok()?;
        Some(graph.runtime_image())
    }

    pub(in super::super) fn format_schema_type_reference(
        &self,
        type_ref: TypeReferenceHandle,
    ) -> String {
        use syntax_trees::types::TypeReferenceNode;
        if !type_ref.is_valid() {
            return String::new();
        }
        match self.syntax.type_references.type_reference(type_ref) {
            TypeReferenceNode::Named(name) => name.as_str(self.syntax).to_owned(),
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                let base = base_name.as_str(self.syntax).to_owned();
                let args = self
                    .syntax
                    .type_references
                    .type_reference_handles(*arguments);
                if args.is_empty() {
                    base
                } else {
                    let formatted: Vec<String> = args
                        .iter()
                        .map(|&arg| self.format_schema_type_reference(arg))
                        .collect();
                    format!("{base}<{}>", formatted.join(", "))
                }
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let base_str = self.format_schema_type_reference(*base_type);
                let domain_names: Vec<String> = self
                    .syntax
                    .type_references
                    .constraints(*constraints)
                    .iter()
                    .map(|constraint| constraint.name.as_str(self.syntax).to_owned())
                    .collect();
                if domain_names.is_empty() {
                    base_str
                } else {
                    format!("{base_str} in {}", domain_names.join(" + "))
                }
            }
            TypeReferenceNode::Reference {
                access, referee, ..
            } => {
                let prefix = match access {
                    language_core::ReferenceAccess::Shared => "@",
                    language_core::ReferenceAccess::Mutable => "@mutable ",
                    language_core::ReferenceAccess::WriteOnly => "@write ",
                };
                format!("{prefix}{}", self.format_schema_type_reference(*referee))
            }
            TypeReferenceNode::Slice { element_type, .. } => {
                format!("[{}]", self.format_schema_type_reference(*element_type))
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
                ..
            } => {
                format!(
                    "[{}; {length:?}]",
                    self.format_schema_type_reference(*element_type)
                )
            }
            TypeReferenceNode::Unit => "()".to_owned(),
            other => format!("{other:?}"),
        }
    }

    pub(in super::super) fn bind_boundary_member(
        &mut self,
        member: SymbolId,
        boundary: BoundaryMachineId,
    ) {
        if let Some(index) = self.ensure_symbol_slot(member.raw()) {
            self.symbol_to_boundary[index] = Some(boundary);
        }
    }

    pub(crate) fn boundary_for_symbol(&self, symbol_id: u32) -> Option<BoundaryMachineId> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_boundary
            .get((symbol_id - 1) as usize)
            .copied()
            .flatten()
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
            .filter(|(_, row)| row.declaration.callable == name);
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
    pub(in super::super) fn numeric_conversion(
        &self,
        operation: language_core::float_operations::FloatDeclaration,
        source: ScalarType,
        target: ScalarType,
    ) -> Option<BoundaryMachineId> {
        let mut candidates = self
            .numeric_boundaries
            .iter()
            .filter_map(|&(boundary, declared)| {
                if declared != operation {
                    return None;
                }
                let row = self.boundaries.row(boundary)?;
                (row.kind == BoundaryRequirementKind::Machine
                    && row.signature.parameters.len() == 1
                    && row.signature.parameters[0].scalar() == Some(source)
                    && row.signature.result.and_then(ValueType::scalar) == Some(target))
                .then_some(boundary)
            });
        let selected = candidates.next()?;
        candidates.next().is_none().then_some(selected)
    }

    pub(crate) fn intern_float_unary_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        format: IeeeFloatFormat,
    ) -> BoundaryMachineId {
        let float_ty = ValueType::plain(ScalarType::IeeeFloat(format));
        self.intern_float_operator_boundary(operation, vec![float_ty], float_ty)
    }

    pub(crate) fn intern_float_binary_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        format: IeeeFloatFormat,
        is_comparison: bool,
    ) -> BoundaryMachineId {
        let float_ty = ValueType::plain(ScalarType::IeeeFloat(format));
        let result_ty = if is_comparison {
            ValueType::plain(ScalarType::Boolean)
        } else {
            float_ty
        };
        self.intern_float_operator_boundary(operation, vec![float_ty, float_ty], result_ty)
    }

    fn intern_float_operator_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        parameters: Vec<ValueType>,
        result_ty: ValueType,
    ) -> BoundaryMachineId {
        let name = operation.name;
        if let Some(&(existing, _)) = self.numeric_boundaries.iter().find(|(id, candidate)| {
            *candidate == operation
                && self
                    .boundaries
                    .row(*id)
                    .is_some_and(|row| row.signature.parameters == parameters)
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
            parameters,
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: Some(result_ty),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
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
            let id = self.records.push(RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "str".to_owned(),
                shape: StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            });
            self.record_metadata.push(LoweredRecordMetadata {
                owner: None,
                field_names: Vec::new(),
                case_names: Vec::new(),
                case_field_names: CaseFieldNames::new(),
            });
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
        for (existing_id, rec) in self.records.iter() {
            if rec.shape == target_shape {
                return existing_id;
            }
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
        let record_id = self.records.push(RecordType {
            multiplicity: match access {
                StructuralAccess::SharedBorrow => StructuralMultiplicity::Unrestricted,
                StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
                | StructuralAccess::Owned => StructuralMultiplicity::Affine,
            },
            cleanup: None,
            identity,
            shape: target_shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        record_id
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
        for (existing_id, record) in self.records.iter() {
            if let StorageShape::FixedArray {
                element: existing_elem,
                qualification: existing_qual,
                length: existing_len,
            } = record.shape
                && existing_elem == element
                && existing_qual == qualification
                && existing_len == length
            {
                return existing_id;
            }
        }
        let len_label = match length {
            ArrayExtent::Literal(n) => format!("{n}"),
            ArrayExtent::Application(app) => format!("app#{}", app.get()),
            ArrayExtent::Parameter { .. } => "param".to_owned(),
        };
        let identity = format!(
            "[#{}{}; {len_label}]",
            element.get(),
            self.qualification_identity_suffix(qualification),
        );
        let record_id = self.records.push(RecordType {
            multiplicity,
            cleanup: None,
            identity,
            shape: StorageShape::FixedArray {
                element,
                qualification,
                length,
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        record_id
    }

    pub(crate) fn intern_bounded_owned_bytes_record(&mut self, capacity: u64) -> StructuralTypeId {
        let target_shape =
            StorageShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity });
        for (existing_id, record) in self.records.iter() {
            if record.shape == target_shape && record.multiplicity == StructuralMultiplicity::Affine
            {
                return existing_id;
            }
        }
        let record_id = self.records.push(RecordType {
            multiplicity: StructuralMultiplicity::Affine,
            cleanup: None,
            identity: format!("activation_backing#{capacity}"),
            shape: target_shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        record_id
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
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("stored reference to rigid type"),
                ));
            }
        };
        for (existing_id, record) in self.records.iter() {
            if record.shape
                == (StorageShape::Reference {
                    referent: referent_record_id,
                    access,
                })
            {
                return Ok(existing_id);
            }
        }
        let multiplicity = match access {
            StructuralAccess::SharedBorrow => StructuralMultiplicity::Unrestricted,
            StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
            | StructuralAccess::Owned => StructuralMultiplicity::Affine,
        };
        let record_id = self.records.push(RecordType {
            multiplicity,
            cleanup: None,
            identity: format!("@{access:?}#{referent_record_id:?}"),
            shape: StorageShape::Reference {
                referent: referent_record_id,
                access,
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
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
            identity,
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
            application,
            conformance: None,
            requirement,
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
        let slot_index = (type_id.raw() - 1) as usize;
        if self.type_to_callable_contract.len() <= slot_index {
            self.type_to_callable_contract.resize(slot_index + 1, None);
        }
        self.type_to_callable_contract[slot_index] = Some(contract_id);
    }

    pub(super) fn callable_contract_for_type(&self, type_id: TypeId) -> Option<CallableContractId> {
        self.type_to_callable_contract
            .get((type_id.raw() - 1) as usize)
            .copied()
            .flatten()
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
            return Err(refuse(
                machine,
                Construct::Machine,
                Unserved::Call("invalid sealed observation call"),
            ));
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
            return Err(refuse(
                machine,
                Construct::Machine,
                Unserved::Expression("CPU feature queries never suspend or block"),
            ));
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
                _ => {}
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
            .is_some_and(|target| {
                matches!(
                    target,
                    PreparedCallTarget::Machine { .. } | PreparedCallTarget::Provider { .. }
                )
            })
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
