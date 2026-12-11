#![deny(clippy::wildcard_enum_match_arm)]

use super::*;

impl<'t> Program<'t> {
    /// A borrowed slice's location query selects its first live element.
    pub(in crate::read) fn alignment_view_element(
        &mut self,
        id: MachineId,
        record: semantic_vocabulary::StructuralTypeId,
    ) -> Checked<Option<semantic_vocabulary::StructuralTypeId>> {
        use crate::body::StorageShape;
        use semantic_vocabulary::ScalarType;
        use terminal_psi::ByteSequenceCarrier;
        Ok(match self.data_type(id, record)?.shape {
            StorageShape::ElementView { element, .. } => Some(element),
            StorageShape::ByteSequence(
                ByteSequenceCarrier::BorrowedView { .. } | ByteSequenceCarrier::BoundedView { .. },
            ) => {
                let byte = semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    8,
                )
                .expect("u8 is valid");
                Some(self.plain_scalar_storage(id, ScalarType::Integer(byte))?)
            }
            StorageShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. })
            | StorageShape::Opaque
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::TypeParameter(_)
            | StorageShape::Record(_)
            | StorageShape::Sum(_)
            | StorageShape::Reference { .. }
            | StorageShape::FixedArray { .. }
            | StorageShape::AtomicCell(..)
            | StorageShape::PrimitiveScalar { .. } => None,
        })
    }

    /// Capture a live location once. Borrowed slices keep the first-element
    /// obligation even when no scalar value is loaded from the element.
    pub(super) fn storage_location(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        source: SourceOrigin,
        query: terminal_psi::StorageLocationQuery,
    ) -> Checked<Expression> {
        use semantic_vocabulary::ScalarType;
        use terminal_psi::StorageLocationQuery;
        let invalid = || {
            crate::reject(
                id,
                source,
                match query {
                    StorageLocationQuery::Address => {
                        "address_of needs an ordinary reference to addressable storage"
                    }
                    StorageLocationQuery::Alignment => {
                        "location alignment needs an accessible place, reference or nonempty borrowed slice"
                    }
                },
            )
        };
        let [operand] = self
            .typed
            .expression_table
            .expression_handles(call.arguments)
        else {
            return Err(invalid());
        };
        let mut place = self.expression(id, slots, *operand, None)?;
        // A borrowed formal is represented directly by its lent place. A named
        // or projected descriptor in value position already crosses Referent.
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only direct slots and referent projections denote an existing
        // borrowed place; every other expression produces a fresh value.
        let mut reference = match &place.kind {
            ExpressionKind::Slot(slot) => slots[*slot].borrowed.is_some(),
            ExpressionKind::Referent(_) => matches!(
                self.node(id, *operand)?,
                ExpressionNode::Name(_) | ExpressionNode::Member(_) | ExpressionNode::Indexed(_)
            ),
            _ => false,
        };
        let mut first_element = None;
        let mut first_element_contract = None;
        if let Some(ty @ ValueType::Record(record, _, _)) = place.result {
            if !reference && let Some((referent, _)) = self.reference_referent(id, ty)? {
                reference = true;
                place = Expression {
                    call_context: None,
                    source: place.source,
                    result: Some(referent),
                    kind: ExpressionKind::Referent(Box::new(place)),
                };
            } else if query == StorageLocationQuery::Alignment {
                first_element = self.alignment_view_element(id, record)?;
                if let Some(elem) = first_element {
                    use language_core::sealed_intrinsics::CollectionPrimitive;
                    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
                    let u64_scalar = ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"),
                    );
                    let (primitive, extent) = if let crate::body::StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. },
                    ) = self.data_type(id, record)?.shape
                    {
                        (
                            CollectionPrimitive::BorrowArray,
                            Some(terminal_semantics::CollectionExtent::Fixed(capacity)),
                        )
                    } else {
                        (CollectionPrimitive::Borrow, None)
                    };
                    let target_symbol = self.sealed_collection_declaration(id, primitive)?;
                    let elem_vt =
                        self.storage_value_type(id, elem, crate::body::Qualification::NONE)?;
                    first_element_contract = Some(Box::new(self.read_collection_contract(
                        id,
                        target_symbol,
                        primitive,
                        ty,
                        Some(u64_scalar),
                        Some(elem_vt),
                        None,
                        extent,
                    )?));
                }
            }
        }
        if query == StorageLocationQuery::Address && !reference {
            return Err(invalid());
        }
        if first_element.is_none()
            && !matches!(place.kind, ExpressionKind::Referent(_))
            && !names_storage(&place)
        {
            return Err(invalid());
        }
        let home = if let (ExpressionKind::Slot(slot), Some(value @ ValueType::Scalar(scalar, _))) =
            (&place.kind, place.result)
            && !slots[*slot].homed
            && slots[*slot].borrowed.is_none()
        {
            let plain = self.plain_scalar_reference(id, scalar)?;
            let reference = if let Some(policy) = value.policy() {
                let carrier = self.typed.type_reference_symbol(plain);
                self.typed
                    .type_reference_table
                    .find_arithmetic_result_type_reference(
                        carrier,
                        crate::body::Policy::domain(Some(policy)),
                    )
                    .ok_or_else(invalid)?
            } else {
                plain
            };
            let storage = self.storage_type(id, reference, value)?;
            Some(self.data_type(id, storage)?.identity.clone())
        } else {
            None
        };
        let result = match query {
            StorageLocationQuery::Address => self.address_type,
            StorageLocationQuery::Alignment => semantic_vocabulary::IntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                64,
            )
            .expect("u64 is valid"),
        };
        Ok(Expression {
            call_context: None,
            source,
            result: Some(ValueType::plain(ScalarType::Integer(result))),
            kind: ExpressionKind::StorageLocation {
                query,
                place: Box::new(place),
                home,
                first_element,
                first_element_contract,
            },
        })
    }

    /// `size_of::<T>()` and `align_of::<T>()` (layouts/plans.md, "These forms
    /// take data types") measure the operand's existing physical storage.
    /// Records keep their selected layout; primitive carriers use their
    /// registered builtin storage. Forming a qualified type for this query
    /// establishes no value or permission. The selected target supplies the
    /// actual measurement.
    pub(in crate::read) fn layout_query(
        &mut self,
        id: MachineId,
        call: &TableCallExpression,
        query: &crate::source_state::expression::DataLayoutQueryRequest,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        let crate::source_state::expression::DataLayoutQueryRequest::Type { kind, operand } = query
        else {
            return Err(identity(id, "alignment of a live storage location"));
        };
        if !operand.type_reference.is_valid()
            || !call.arguments.is_empty()
            || !call.evidence_arguments.is_empty()
            || call.receiver.is_valid()
        {
            return Err(crate::reject(
                id,
                source,
                "layout query requires exactly one type operand and no value, receiver, or evidence arguments",
            ));
        }
        let value = self.value_type(id, operand.type_reference)?;
        let subject = match value {
            ValueType::Record(subject, _, _) => subject,
            ValueType::Scalar(..) => self.storage_type(id, operand.type_reference, value)?,
            ValueType::Rigid(_) => {
                return Err(refuse_at(
                    id,
                    Unserved::Call("layout query with an unresolved storage carrier"),
                ));
            }
        };
        let measurement = match kind {
            DataLayoutQueryKind::Size => terminal_psi::LayoutMeasurement::Size,
            DataLayoutQueryKind::Alignment => terminal_psi::LayoutMeasurement::Alignment,
        };
        let scalar_type = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .map_err(|_| identity(id, "u64 carrier"))?,
        );
        let application = self
            .scalar_applications
            .layout(subject, measurement, scalar_type)
            .map_err(|reason| identity(id, reason))?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::ScalarApplication { application },
            result: Some(ValueType::plain(scalar_type)),
            source,
        })
    }

    /// `code_layout::<SelectedMachine<Arguments>>()` creates an executable
    /// demand on the exact closed machine application and returns its late
    /// native `CodeLayout` record without invoking the body.
    pub(in crate::read) fn native_code_layout_query(
        &mut self,
        id: MachineId,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        request: &crate::source_state::expression::NativeCodeLayoutRequest,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if !call.arguments.is_empty()
            || !call.evidence_arguments.is_empty()
            || call.receiver.is_valid()
        {
            return Err(crate::reject(
                id,
                source,
                "`code_layout` requires no value, receiver, or evidence arguments",
            ));
        }
        if request.operand.application.is_some() {
            return Err(crate::reject(
                id,
                source,
                "`code_layout` requires a closed executable machine application",
            ));
        }
        if !request.operand.symbol.is_valid()
            || self
                .typed
                .machine_by_own_or_state_symbol(request.operand.symbol)
                .is_none()
        {
            return Err(crate::reject(
                id,
                source,
                "`code_layout` requires one exact executable machine application; data and proof-only declarations have no native realization",
            ));
        }
        let target = self.call_target_symbol(id, request.operand.symbol)?;
        self.visible_to(id, target)?;
        let machine = self.machine(target)?;
        let result_reference = self
            .typed
            .expression_table
            .constructed_value_type_reference(handle);
        if !result_reference.is_valid() {
            return Err(identity(
                id,
                "code_layout lost its canonical CodeLayout result type",
            ));
        }
        let result = match self.value_type(id, result_reference)? {
            ValueType::Record(record, qualification, regions) => {
                // `CodeLayout<'code>` points at immutable program code regions,
                // so it satisfies any expected `'code` lifetime on the same
                // carrier (mirroring quoted byte literals).
                let regions = if let Some(ValueType::Record(expected_record, _, expected_regions)) =
                    expected
                    && expected_record == record
                    && expected_regions != crate::body::Regions::NONE
                {
                    expected_regions
                } else if regions == crate::body::Regions::NONE {
                    let lifetime = self.fresh_region();
                    self.intern_regions(vec![lifetime])
                } else {
                    regions
                };
                ValueType::Record(record, qualification, regions)
            }
            other @ (ValueType::Scalar(..) | ValueType::Rigid(_)) => other,
        };
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::NativeCodeLayout { machine },
            result: Some(result),
            source,
        })
    }

    /// `address_of::<SelectedMachine<Arguments>>()` creates an executable
    /// demand on the exact closed machine application and exposes its runtime
    /// entry address without invoking the body.
    pub(in crate::read) fn machine_address_query(
        &mut self,
        id: MachineId,
        operand: &crate::source_state::expression::StaticMachineArgument,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if operand.application.is_some() {
            return Err(crate::reject(
                id,
                source,
                "`address_of` requires a closed executable machine application",
            ));
        }
        if !operand.symbol.is_valid()
            || operand.const_literal.is_some()
            || operand.evidence_projection.is_some()
            || self
                .typed
                .machine_by_own_or_state_symbol(operand.symbol)
                .is_none()
        {
            return Err(crate::reject(
                id,
                source,
                "`address_of` requires one exact executable machine application; data and proof-only declarations have no executable address",
            ));
        }
        let target = self.call_target_symbol(id, operand.symbol)?;
        self.visible_to(id, target)?;
        let machine = self.machine(target)?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::MachineAddress { machine },
            result: Some(ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                self.address_type,
            ))),
            source,
        })
    }

    /// A sealed ordinary borrow returns the source's existing permission.
    /// Its closed result belongs to the actual application, never to the
    /// type a caller hopes to receive. Other interpretations still need
    /// their evaluated policy, content, profile and resident correspondence.
    pub(super) fn borrow_factory_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use crate::source_state::expression::AccessBorrowBacking;
        use crate::source_state::types::TypeReferenceNode;

        let typed = self.typed;
        let Some(factory) = typed.access_borrow_factory(call.target_symbol).copied() else {
            return Ok(None);
        };
        let foreign = |reason| identity(id, reason);
        self.visible_to(id, factory.factory)?;
        self.direct_selection(
            id,
            call.target_symbol,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        if call.receiver.is_valid() {
            let namespace = typed
                .expression_table
                .name_path_node(call.receiver)
                .map_or_else(SymbolHandle::invalid, |path| path.symbol);
            if !self.names_requirement(call.target_symbol, namespace) {
                return Err(crate::reject(
                    id,
                    source,
                    "sealed borrow does not take a runtime receiver",
                ));
            }
        }
        if !call.evidence_arguments.is_empty() {
            return Err(crate::reject(
                id,
                source,
                "sealed borrow does not accept evidence arguments",
            ));
        }
        if call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return Err(crate::reject(
                id,
                source,
                "sealed borrow cannot acknowledge suspend or block",
            ));
        }
        if call.build_selection.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.requirement_application.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.static_machine_parameter.is_valid()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
        {
            return Err(foreign("sealed borrow carries conflicting call metadata"));
        }
        let signature = typed
            .bodyless_callable_signature(call.authored_machine_application, call.target_symbol)
            .map_err(foreign)?
            .ok_or_else(|| foreign("sealed borrow has no prepared closed declaration contract"))?;
        if !self.owns_call_arguments(
            id,
            call.authored_machine_application,
            factory.factory,
            &call.machine_arguments,
        ) {
            return Err(foreign(
                "sealed borrow application belongs to another source call owner",
            ));
        }
        if !signature.type_parameters.is_empty()
            || !signature.conformance_bounds.is_empty()
            || !signature.invokes.is_empty()
            || signature.suspends
            || signature.blocks
            || signature.service_reach_is_installation_bound
            || signature.service_reach_row != crate::source_tables::ServiceReachRowTable::EMPTY_ROW
            || signature.contract_axes != language_core::CallableContractAxes::CLOSED_NONE
            || signature.termination_guarantee
                != (source_declarations::TerminationGuarantee::Terminates {
                    premises: Vec::new(),
                })
            || !typed
                .service_reach_rows
                .services(signature.service_reach_row)
                .is_empty()
        {
            return Err(foreign(
                "sealed borrow closed declaration changed its static or operational contract",
            ));
        }
        let bound_type =
            |parameter| self.bound_type_argument(call.authored_machine_application, parameter);
        let source_type = bound_type(factory.source_parameter)
            .ok_or_else(|| foreign("sealed borrow lost its exact source type argument"))?;
        let view_type = bound_type(factory.view_parameter)
            .ok_or_else(|| foreign("sealed borrow lost its complete view type argument"))?;
        let Some([parameter]) = typed.state_signature_parameters(signature).as_array() else {
            return Err(foreign(
                "sealed borrow closed declaration needs one source parameter",
            ));
        };
        let TypeReferenceNode::Reference {
            referee: declared_source,
            access: source_access,
            ..
        } = typed
            .type_reference_table
            .type_reference(parameter.type_reference)
        else {
            return Err(foreign(
                "sealed borrow source parameter is not its declared reference",
            ));
        };
        let TypeReferenceNode::Reference {
            referee: declared_view,
            access: result_access,
            ..
        } = typed
            .type_reference_table
            .type_reference(signature.return_type)
        else {
            return Err(foreign(
                "sealed borrow result is not its declared reference",
            ));
        };
        let same_index = |scope: &crate::source_state::SourceTypeScope, reference, bound| {
            scope
                .index_identity(typed, reference)
                .is_some_and(|identity| scope.index_identity(typed, bound) == Some(identity))
        };
        if !same_index(&self.source_scope, *declared_view, view_type)
            || *source_access != factory.access
            || *result_access != factory.access
            || parameter.is_const
            || parameter.relevance.is_erased()
            || parameter.is_mutable != (factory.access == ReferenceAccess::Mutable)
        {
            return Err(foreign(
                "sealed borrow closed signature differs from its source and view binders",
            ));
        }
        let [argument] = typed.expression_table.expression_handles(call.arguments) else {
            return Err(crate::reject(
                id,
                source,
                "sealed borrow requires exactly one actual source argument",
            ));
        };
        if let AccessBorrowBacking::Resident {
            placement_parameter,
            extent,
            granted,
            resident,
        } = factory.backing
        {
            let placement = bound_type(placement_parameter)
                .ok_or_else(|| foreign("resident borrow lost its exact placement argument"))?;
            let (expected, false, Some(loan)) = self.formal(id, parameter)? else {
                return Err(foreign(
                    "resident backing is not a borrowed source parameter",
                ));
            };
            let ValueType::Record(record, qualification, _) = expected else {
                return Err(foreign("resident backing has no retained extent carrier"));
            };
            let domains = qualification.domains;
            let instance = domains
                .members()
                .find(|domain| domain.declaration == resident);
            let Some([declared_placement, declared_schema]) = instance
                .and_then(|domain| typed.domain_arguments_for_instance(resident, domain.identity))
            else {
                return Err(foreign("resident borrow lost its closed domain arguments"));
            };
            let granted_instance = domains.members().find(|domain| {
                domain.declaration == granted
                    && typed
                        .domain_definition(granted)
                        .is_some_and(|definition| definition.semantic_id == domain.identity)
            });
            if self
                .record_sources
                .get(record)
                .map(|source| source.declaration)
                != Some(extent)
                || qualification.policy.is_some()
                || domains.members().count() != 2
                || granted_instance.is_none()
                || !same_index(&self.source_scope, *declared_placement, placement)
                || !same_index(&self.source_scope, *declared_schema, source_type)
            {
                return Err(foreign(
                    "closed resident backing differs from its declared extent, placement or source schema",
                ));
            }

            // Establish the ordinary input loan, including its invariant type
            // arguments, before asking for evidence to interpret the content.
            let (actual, _) = self.lent(id, slots, *argument, &loan, expected)?;
            let carried = self.borrowed_argument_type(id, slots, &actual, expected, &loan)?;
            if !self.same_type(carried, expected) {
                return Err(self.mistyped(
                    id,
                    argument_source(&actual),
                    crate::read::rejections::Destination::Parameter,
                    Some(expected),
                    carried,
                    "resident loan and source parameter have different referent types",
                ));
            }
            // A layout may change the view's representation. Its qualification
            // must still include the domains of the original placement.
            let placement = self.resident_index(id, source, placement, source_type)?;
            let view_value = self.local_type(id, view_type)?;
            let mut view = self.effective_qualification(view_value);
            let access_view_info = match view_value {
                ValueType::Record(view_carrier, _, _) => self
                    .access_view_for_carrier(view_carrier)
                    .map(|access_view| (access_view.domain, access_view.schema)),
                ValueType::Scalar(..) | ValueType::Rigid(_) => None,
            };
            if let Some((access_domain, _)) = access_view_info
                && let Some(domains) = view.domains.with(access_domain)
            {
                view.domains = domains;
            }
            if !placement.domains.is_subset_of(&view.domains) {
                return Err(crate::reject(
                    id,
                    source,
                    format!(
                        "the resident placement carries {}, but the requested view carries {}",
                        self.domains_named(placement),
                        self.domains_named(view),
                    ),
                ));
            }
            let (_, access_view_schema) = access_view_info.ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Call(
                        "resident view needs evaluated layout, content, profile and policy custody",
                    ),
                )
            })?;
            let source_value = self.local_type(id, source_type)?;
            let ValueType::Record(source_record, _, _) = source_value else {
                return Err(foreign("resident source schema is not a record"));
            };
            if access_view_schema != source_record {
                return Err(crate::reject(
                    id,
                    source,
                    "resident view schema disagrees with the resident content schema",
                ));
            }
            let (base_field, length_field) = self.extent_geometry_fields(id, record)?;
            let granted_domain = granted_instance.expect("checked above");
            let resident_domain = instance.expect("checked above");
            let ExpressionKind::Borrow { place, .. } = actual.kind else {
                return Err(foreign("resident loan is not a direct place borrow"));
            };
            let result = self.local_type(id, signature.return_type)?;
            let regions = self.formed_loan_regions(id, slots, &place)?;
            let result = crate::read::places::with_regions(result, regions);
            return Ok(Some(Expression {
                call_context: None,
                result: Some(result),
                kind: ExpressionKind::EstablishAccessReference {
                    access: factory.access,
                    place,
                    resident: Some(crate::body::ReadResidentReference {
                        extent_carrier: record,
                        base: base_field,
                        length: length_field,
                        granted: granted_domain,
                        resident: resident_domain,
                    }),
                },
                source,
            }));
        }
        // Ordinary identity views can return a loan only when no remaining
        // contract needs evidence. A resident argument mismatch is an error
        // even when the closed header also has predicate obligations.
        if !signature.contracts.is_empty() {
            return Err(refuse_at(
                id,
                Unserved::Call("sealed borrow needs its complete static or operational contract"),
            ));
        }
        if !same_index(&self.source_scope, *declared_source, source_type) {
            return Err(foreign(
                "sealed borrow closed source differs from its source binder",
            ));
        }
        let source_value = self.local_type(id, source_type)?;
        let view_value = self.local_type(id, view_type)?;
        if let ValueType::Record(view_carrier, view_qual, _) = view_value
            && let ValueType::Record(source_record, source_qual, _) = source_value
            && view_qual == Qualification::NONE
            && source_qual == Qualification::NONE
            && self
                .access_view_for_carrier(view_carrier)
                .is_some_and(|access_view| access_view.schema == source_record)
        {
            let (expected, false, Some(loan)) = self.formal(id, parameter)? else {
                return Err(foreign(
                    "placed RAM borrow is not a borrowed source parameter",
                ));
            };
            let (actual, _) = self.lent(id, slots, *argument, &loan, expected)?;
            let ExpressionKind::Borrow { place, .. } = actual.kind else {
                return Err(foreign("placed RAM loan is not a direct place borrow"));
            };
            let result = self.local_type(id, signature.return_type)?;
            let regions = self.formed_loan_regions(id, slots, &place)?;
            let result = crate::read::places::with_regions(result, regions);
            return Ok(Some(Expression {
                call_context: None,
                result: Some(result),
                kind: ExpressionKind::EstablishAccessReference {
                    access: factory.access,
                    place,
                    resident: None,
                },
                source,
            }));
        }
        if !self.same_type(Some(source_value), view_value) {
            return Err(refuse_at(
                id,
                Unserved::Call(
                    "a different qualified view needs evaluated policy, layout and backing correspondence",
                ),
            ));
        }
        let result = self.local_type(id, signature.return_type)?;
        Ok(Some(
            self.borrow_value(id, slots, *argument, result, source)?,
        ))
    }
}
