// Lower bracket syntax and authenticated collection calls to the same checked places.
use super::*;
use language_core::ReferenceAccess;
use symbol_resolved_trees::side_table::CoreObservation;

pub(super) enum Selection {
    Element(ExpressionHandle),
    Range(Option<ExpressionHandle>, Option<ExpressionHandle>),
}

impl BodyLowerer<'_, '_> {
    fn bind_collection_contract(
        &self,
        handle: ExpressionHandle,
        place: &mut Expression,
    ) -> Checked<()> {
        let scope = self.boundary_call_site_scope();
        let slot = self.context.dense_index.expression_slot(handle);
        let missing = || {
            Unserved::Call("missing instantiated collection contract").at_machine(self.machine_id)
        };
        let (_, _, declared) = self
            .context
            .collection_contracts
            .iter()
            .find(|(caller, index, _)| *caller == scope && Some(*index) == slot)
            .ok_or_else(missing)?;
        match &mut place.kind {
            ExpressionKind::Index { contract, .. }
            | ExpressionKind::ByteElement { contract, .. }
            | ExpressionKind::CollectionSubslice { contract, .. } => {
                let contract = std::sync::Arc::make_mut(contract);
                let extent = contract.extent.take();
                *contract = declared.clone();
                contract.extent = extent;
            }
            ExpressionKind::CollectionView { contract, .. } => {
                *contract = Some(std::sync::Arc::new(declared.clone()));
            }
            _ => return Err(missing()),
        }
        Ok(())
    }
    pub(super) fn lower_collection_selection(
        &mut self,
        collection: ExpressionHandle,
        selection: Selection,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let raw_base = self.lower_expression(collection)?;
        let base = match raw_base.kind {
            ExpressionKind::Borrow { place, .. } => std::sync::Arc::unwrap_or_clone(place),
            _ => raw_base,
        };
        let Some(ValueType::Record(base_record_id, _, _)) = base.result else {
            return Err(
                Unserved::Expression("indexing on non-collection base").at_machine(self.machine_id)
            );
        };
        let (base, base_record_id) = self.project_record(base, base_record_id);
        let base_shape = self
            .context
            .records
            .get(base_record_id)
            .map(|record| record.shape.clone())
            .ok_or_else(|| {
                Unserved::Expression("missing record shape for indexed collection")
                    .at_machine(self.machine_id)
            })?;

        // Range indexing: `collection[start..end]` -> CollectionView (for FixedArray)
        // followed by CollectionSubslice when bounds are present.
        let index = match selection {
            Selection::Element(index) => index,
            Selection::Range(start, end) => {
                let start = start
                    .map(|handle| self.lower_collection_index(handle).map(std::sync::Arc::new))
                    .transpose()?;
                let end = end
                    .map(|handle| self.lower_collection_index(handle).map(std::sync::Arc::new))
                    .transpose()?;
                let slice_result = match base_shape {
                    StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { access: Some(_) },
                    )
                    | StorageShape::ElementView {
                        access: Some(_), ..
                    } => Some(ValueType::record(base_record_id)),
                    _ => result_type.or(Some(ValueType::record(base_record_id))),
                };
                let view_element_and_qual = match base_shape {
                    StorageShape::FixedArray {
                        element,
                        qualification,
                        ..
                    } => Some((element, qualification)),
                    StorageShape::ElementView {
                        element,
                        qualification,
                        access: None | Some(terminal_psi::StructuralAccess::MutableBorrow),
                        ..
                    } if is_place_expression(&base) => Some((element, qualification)),
                    StorageShape::ByteSequence(carrier)
                        if is_place_expression(&base)
                            && !matches!(
                                carrier,
                                terminal_psi::ByteSequenceCarrier::BorrowedView {
                                    access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                                }
                            ) =>
                    {
                        Some((self.byte_element_record(), crate::body::Qualification::NONE))
                    }
                    _ => None,
                };
                let view_base = if let Some((element, qualification)) = view_element_and_qual {
                    let view_record = self.context.intern_collection_view_record(
                        element,
                        qualification,
                        terminal_psi::StructuralAccess::SharedBorrow,
                    );
                    let view_type = Some(ValueType::record(view_record));
                    let view_expression = Expression::new(
                        ExpressionKind::CollectionView {
                            base: std::sync::Arc::new(self.shared_borrow_place(collection, base)),
                            access: language_core::ReferenceAccess::Shared,
                            element,
                            contract: None,
                        },
                        view_type,
                        source,
                    );
                    if start.is_none() && end.is_none() {
                        return Ok(view_expression);
                    }
                    view_expression
                } else {
                    base
                };
                let subslice_result = view_base.result.or(slice_result);
                let contract = std::sync::Arc::new(default_range_contract());
                return Ok(Expression::new(
                    ExpressionKind::CollectionSubslice {
                        base: std::sync::Arc::new(view_base),
                        start,
                        end,
                        contract,
                    },
                    subslice_result,
                    source,
                ));
            }
        };
        let index = self.lower_collection_index(index)?;
        match base_shape {
            StorageShape::ByteSequence(_) => {
                let u8_scalar =
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"));
                let element = self
                    .context
                    .intern_scalar_element_record(u8_scalar, crate::body::Qualification::NONE);
                let contract =
                    std::sync::Arc::new(default_index_contract(CollectionPrimitive::Read));
                Ok(Expression::new(
                    ExpressionKind::ByteElement {
                        base: std::sync::Arc::new(base),
                        index: std::sync::Arc::new(index),
                        element,
                        contract,
                    },
                    result_type.or(Some(ValueType::plain(u8_scalar))),
                    source,
                ))
            }
            StorageShape::FixedArray {
                element,
                qualification,
                length,
            } => {
                let base_elem =
                    element_value_type_for_record(&self.context, element, qualification);
                let elem_result = match (base_elem, result_type) {
                    (Some(base_ty), Some(rt @ ValueType::Scalar(_, qual)))
                        if qual != crate::body::Qualification::NONE
                            && base_ty.erased() == rt.erased() =>
                    {
                        Some(rt)
                    }
                    (Some(base_ty), _) => Some(base_ty),
                    (None, rt) => rt,
                };
                let mut contract = default_index_contract(CollectionPrimitive::ReadArray);
                let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                match length {
                    terminal_psi::ArrayExtent::Literal(array_len) => {
                        contract.extent =
                            ScalarTerm::integer_literal(u64_ty, bignum::BigInt::from(array_len))
                                .ok();
                    }
                    terminal_psi::ArrayExtent::Application(application) => {
                        contract.extent = Some(ScalarTerm::Application {
                            application,
                            scalar_type: ScalarType::Integer(u64_ty),
                        });
                    }
                    terminal_psi::ArrayExtent::Parameter { .. } => {}
                }
                let contract = std::sync::Arc::new(contract);
                Ok(Expression::new(
                    ExpressionKind::Index {
                        base: std::sync::Arc::new(base),
                        index: std::sync::Arc::new(index),
                        contract,
                    },
                    elem_result,
                    source,
                ))
            }
            StorageShape::ElementView {
                element,
                qualification,
                ..
            } => {
                let base_elem =
                    element_value_type_for_record(&self.context, element, qualification);
                let elem_result = match (base_elem, result_type) {
                    (Some(base_ty), Some(rt @ ValueType::Scalar(_, qual)))
                        if qual != crate::body::Qualification::NONE
                            && base_ty.erased() == rt.erased() =>
                    {
                        Some(rt)
                    }
                    (Some(base_ty), _) => Some(base_ty),
                    (None, rt) => rt,
                };
                let contract =
                    std::sync::Arc::new(default_index_contract(CollectionPrimitive::Read));
                Ok(Expression::new(
                    ExpressionKind::Index {
                        base: std::sync::Arc::new(base),
                        index: std::sync::Arc::new(index),
                        contract,
                    },
                    elem_result,
                    source,
                ))
            }
            _ => Err(
                Unserved::Expression("indexing on unsupported storage shape")
                    .at_machine(self.machine_id),
            ),
        }
    }

    pub(super) fn borrow_selection(
        &mut self,
        target: ExpressionHandle,
        requested: ReferenceAccess,
        mut place: Expression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if matches!(
            place.kind,
            ExpressionKind::CollectionSubslice { .. } | ExpressionKind::CollectionView { .. }
        ) {
            let structural_access = match requested {
                language_core::ReferenceAccess::Shared => {
                    terminal_psi::StructuralAccess::SharedBorrow
                }
                language_core::ReferenceAccess::Mutable => {
                    terminal_psi::StructuralAccess::MutableBorrow
                }
                language_core::ReferenceAccess::WriteOnly => {
                    terminal_psi::StructuralAccess::WriteOnlyBorrow
                }
            };
            let view = match &mut place {
                Expression {
                    kind: ExpressionKind::CollectionSubslice { base, .. },
                    ..
                } => std::sync::Arc::make_mut(base),
                whole => whole,
            };
            if let ExpressionKind::CollectionView {
                base,
                access,
                element,
                ..
            } = &mut view.kind
            {
                if requested != language_core::ReferenceAccess::Shared
                    && (self.is_constant_borrow_root(target) || !self.writable_window_backing(base))
                {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        "a mutable array view requires exclusive access to writable backing storage",
                    ));
                }
                *access = requested;
                let element_qualification = view
                    .result
                    .and_then(|ty| match ty {
                        ValueType::Record(record_id, _, _) => {
                            self.context.records.get(record_id).and_then(|record| {
                                match record.shape {
                                    StorageShape::ElementView { qualification, .. } => {
                                        Some(qualification)
                                    }
                                    _ => None,
                                }
                            })
                        }
                        _ => None,
                    })
                    .unwrap_or(crate::body::Qualification::NONE);
                let view_rec = self.context.intern_collection_view_record(
                    *element,
                    element_qualification,
                    structural_access,
                );
                view.result = Some(ValueType::record(view_rec));
                place.result = view.result;
            } else if let Some(ty) = result_type {
                place.result = Some(ty);
            }
            if requested != language_core::ReferenceAccess::Shared {
                let place_result = place.result;
                return Ok(Expression::new(
                    ExpressionKind::Borrow {
                        access: requested,
                        place: std::sync::Arc::new(place),
                        home: None,
                        window: None,
                    },
                    place_result,
                    source,
                ));
            }
            return Ok(self.shared_borrow_place(target, place));
        }
        if requested != language_core::ReferenceAccess::Shared
            && self.is_constant_borrow_root(target)
        {
            return Err(crate::reject(
                self.machine_id,
                source,
                "a constant has no writable storage",
            ));
        }
        if requested == language_core::ReferenceAccess::Shared {
            place = self.shared_borrow_place(target, place);
        }
        let place_result = place.result;
        let home = if matches!(place.kind, ExpressionKind::Slot(_))
            && let Some(ValueType::Scalar(scalar, qualification)) = place_result
        {
            Some(self.context.scalar_home_identity(scalar, qualification))
        } else {
            None
        };
        Ok(Expression::new(
            ExpressionKind::Borrow {
                access: requested,
                place: std::sync::Arc::new(place),
                home,
                window: None,
            },
            place_result
                .filter(|ty| !ty.qualification().domains.is_empty())
                .or(result_type)
                .or(place_result),
            source,
        ))
    }

    pub(super) fn collection_call(
        &mut self,
        handle: ExpressionHandle,
        operation: CollectionPrimitive,
        arguments: &[ExpressionHandle],
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use CollectionPrimitive::*;
        let (collection, selection, access) = match (operation, arguments) {
            (Read | ReadArray, &[collection, index]) => {
                (collection, Selection::Element(index), None)
            }
            (Borrow | BorrowArray, &[collection, index]) => (
                collection,
                Selection::Element(index),
                Some(ReferenceAccess::Shared),
            ),
            (BorrowMut | BorrowArrayMut, &[collection, index]) => (
                collection,
                Selection::Element(index),
                Some(ReferenceAccess::Mutable),
            ),
            (Range | RangeMut, &[collection, start, end]) => (
                collection,
                Selection::Range(Some(start), Some(end)),
                Some(if operation == Range {
                    ReferenceAccess::Shared
                } else {
                    ReferenceAccess::Mutable
                }),
            ),
            (ArrayView | ArrayViewMut, &[collection]) => (
                collection,
                Selection::Range(None, None),
                Some(if operation == ArrayView {
                    ReferenceAccess::Shared
                } else {
                    ReferenceAccess::Mutable
                }),
            ),
            _ => {
                return Err(Unserved::Call("invalid collection primitive arguments")
                    .at_machine(self.machine_id));
            }
        };
        let mut place =
            self.lower_collection_selection(collection, selection, result_type, source)?;
        self.bind_collection_contract(handle, &mut place)?;
        if let Some(access) = access {
            self.borrow_selection(collection, access, place, result_type, source)
        } else {
            Ok(place)
        }
    }

    pub(super) fn collection_store(
        &mut self,
        handle: ExpressionHandle,
        out: &mut Vec<Statement>,
    ) -> Checked<bool> {
        let Some(call) = self.context.syntax.expressions.call_if_present(handle) else {
            return Ok(false);
        };
        if !matches!(
            self.context
                .core_observation(self.machine_id, handle, call)?,
            Some(CoreObservation::Collection(
                CollectionPrimitive::Write | CollectionPrimitive::WriteArray
            ))
        ) {
            return Ok(false);
        }
        let &[collection, index, operand] = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
        else {
            return Err(
                Unserved::Call("invalid collection write arguments").at_machine(self.machine_id)
            );
        };
        let source = self.origin_for_expression(handle);
        let mut destination =
            self.lower_collection_selection(collection, Selection::Element(index), None, source)?;
        self.bind_collection_contract(handle, &mut destination)?;
        let mut value = self.lower_expression(operand)?;
        if let Some(expected) = destination.result {
            self.coerce_literal_expression(operand, &mut value, expected);
            self.reject_local_borrow_escape(Some(&destination), expected, &value)?;
        }
        out.push(Statement::Store {
            slot_home: None,
            destination,
            value,
            source,
        });
        Ok(true)
    }
}

pub(super) fn element_value_type_for_record(
    context: &SideTableContext<'_>,
    element_record: semantic_vocabulary::StructuralTypeId,
    qualification: crate::body::Qualification,
) -> Option<ValueType> {
    let row = context.records.get(element_record)?;
    match row.shape {
        StorageShape::PrimitiveScalar {
            scalar_type,
            qualification: element_qualification,
        } => {
            let effective_qualification = if qualification.is_none() {
                element_qualification
            } else {
                qualification
            };
            Some(ValueType::Scalar(scalar_type, effective_qualification))
        }
        _ => Some(ValueType::Record(
            element_record,
            qualification,
            crate::body::Regions::NONE,
        )),
    }
}

pub(super) fn default_index_contract(primitive: CollectionPrimitive) -> CollectionContract {
    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let u64_scalar = ScalarType::Integer(u64_type);
    CollectionContract {
        primitive,
        requires: std::sync::Arc::from([Proposition::LessThan(
            ScalarTerm::value(ValueId::new(1).expect("val1"), u64_scalar),
            ScalarTerm::ViewExtent {
                root: PlaceId::new(1).expect("place1"),
                path: Vec::new(),
                scalar_type: u64_type,
            },
        )]),
        ensures: std::sync::Arc::from([]),
        extent: None,
    }
}

fn default_range_contract() -> CollectionContract {
    let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let u64_scalar = ScalarType::Integer(u64_type);
    CollectionContract {
        primitive: CollectionPrimitive::Range,
        requires: std::sync::Arc::from([Proposition::Conjunction(vec![
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(1).expect("val1"), u64_scalar),
                ScalarTerm::value(ValueId::new(2).expect("val2"), u64_scalar),
            ),
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(2).expect("val2"), u64_scalar),
                ScalarTerm::ViewExtent {
                    root: PlaceId::new(1).expect("place1"),
                    path: Vec::new(),
                    scalar_type: u64_type,
                },
            ),
        ])]),
        ensures: std::sync::Arc::from([]),
        extent: None,
    }
}
