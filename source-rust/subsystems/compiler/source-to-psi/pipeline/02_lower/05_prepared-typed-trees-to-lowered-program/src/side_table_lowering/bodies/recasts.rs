//! Lower explicit collection casts. The view owns the loan, and the measured
//! window supplies the proof of a fixed extent or a scaled element count.
use super::*;
use crate::body::Qualification;
use crate::lower::places::borrowed_access;
use language_core::ReferenceAccess;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

impl BodyLowerer<'_, '_> {
    pub(super) fn recast_reference(
        &mut self,
        operand: Expression,
        target: Option<ValueType>,
        access: ReferenceAccess,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let (place, home, window, explicit) = match operand.kind {
            ExpressionKind::Borrow {
                access,
                place,
                home,
                window,
            } => (place, home, window, Some(access)),
            _ => (Box::new(operand), None, None, None),
        };
        let requested = borrowed_access(access);
        let shape = |record| self.context.records.get(record).map(|record| &record.shape);
        let target_is_slice = match target {
            Some(ValueType::Record(destination, ..)) => {
                shape(destination).is_some_and(|view| view.descriptor_length_operation().is_some())
            }
            _ => false,
        };
        if window.is_none()
            && !target_is_slice
            && let ExpressionKind::CollectionSubslice {
                base: subslice_base,
                ..
            } = &place.kind
            && let ExpressionKind::CollectionView {
                base: array_base,
                access: view_access,
                ..
            } = &subslice_base.kind
            && let Some(ValueType::Record(array_record, ..)) = array_base.result
            && let Some(StorageShape::FixedArray {
                element,
                qualification,
                length,
            }) = shape(array_record)
        {
            let (element, qualification, length) = (*element, *qualification, *length);
            let supplied_access = explicit.unwrap_or(*view_access);
            crate::lower::places::require_access(
                self.machine_id,
                source,
                borrowed_access(supplied_access),
                requested,
            )?;
            let Some(length) = length.literal() else {
                return Err(refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Expression("window recast of a symbolic extent"),
                ));
            };
            let count = ValueType::plain(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"),
            ));
            let literal = |value: u64| Expression {
                call_context: None,
                kind: ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(
                    u128::from(value),
                )),
                result: Some(count),
                source,
            };
            let ExpressionKind::CollectionSubslice {
                base: subslice_base,
                start,
                end,
                ..
            } = place.kind
            else {
                unreachable!("matched CollectionSubslice above");
            };
            let ExpressionKind::CollectionView {
                base: array_base, ..
            } = subslice_base.kind
            else {
                unreachable!("matched CollectionView above");
            };
            let start_expr = start.map(|expr| *expr).unwrap_or_else(|| literal(0));
            let end_expr = end.map(|expr| *expr).unwrap_or_else(|| literal(length));
            let borrow_window = match (&start_expr.kind, &end_expr.kind) {
                (
                    ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(first)),
                    ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(last)),
                ) => {
                    let start = u64::try_from(*first).map_err(|_| {
                        crate::reject(
                            self.machine_id,
                            source,
                            "window recast whose start exceeds u64",
                        )
                    })?;
                    let end = u64::try_from(*last).map_err(|_| {
                        crate::reject(
                            self.machine_id,
                            source,
                            "window recast whose end exceeds u64",
                        )
                    })?;
                    if start > end || end > length {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            format!(
                                "the window `{start}..{end}` is not inside the array's {length} elements"
                            ),
                        ));
                    }
                    crate::body::BorrowWindow::Fixed { start, end }
                }
                _ => {
                    let is_byte_array =
                        element_value_type_for_record(self.context, element, qualification)
                            == Some(ValueType::plain(ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                            )));
                    if !is_byte_array {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            "runtime storage recast requires a fixed byte array",
                        ));
                    }
                    crate::body::BorrowWindow::Runtime {
                        start: Box::new(start_expr),
                        end: Box::new(end_expr),
                    }
                }
            };
            let result = match target {
                Some(ValueType::Record(record, ..))
                    if matches!(shape(record), Some(StorageShape::Reference { .. })) =>
                {
                    target
                }
                Some(referent) => Some(ValueType::record(self.context.intern_reference_record(
                    self.machine_id,
                    referent,
                    requested,
                )?)),
                None => None,
            };
            return Ok(Expression {
                call_context: None,
                kind: ExpressionKind::Borrow {
                    access,
                    place: array_base,
                    home: None,
                    window: Some(borrow_window),
                },
                result,
                source,
            });
        }
        if let (Some(ValueType::Record(backing, ..)), Some(ValueType::Record(destination, ..))) =
            (place.result, target)
        {
            let held = explicit
                .or_else(|| match place.kind {
                    ExpressionKind::Slot(slot) => self.scope.borrowed_access(slot),
                    _ => None,
                })
                .map(borrowed_access);
            let (storage, supplied) = match shape(backing) {
                Some(StorageShape::Reference { referent, access }) => (*referent, Some(*access)),
                _ => (backing, held),
            };
            let mismatch = || {
                crate::reject(
                    self.machine_id,
                    source,
                    "a fixed-array cast must preserve the view's element type and access",
                )
            };
            match (shape(storage), shape(destination)) {
                (Some(StorageShape::ElementView { .. }), Some(view))
                    if requested == StructuralAccess::SharedBorrow
                        && view.descriptor_length_operation().is_some() =>
                {
                    // Re-view the captured elements, never the descriptor's
                    // own storage. CollectionView measures this window before
                    // borrowing it and checks the converted count for overflow.
                    let element = match view {
                        StorageShape::ElementView { element, .. } => *element,
                        StorageShape::ByteSequence(_) => self.byte_element_record(),
                        _ => return Err(mismatch()),
                    };
                    let (base, _) = self.project_record(*place, backing);
                    return Ok(collection_view(base, access, element, target, source));
                }
                (
                    Some(StorageShape::FixedArray {
                        element,
                        qualification,
                        ..
                    }),
                    Some(view),
                ) if view.descriptor_length_operation().is_some() => {
                    if supplied != Some(requested)
                        || !self.matching_slice(view, *element, *qualification, requested)
                    {
                        return Err(mismatch());
                    }
                    let (base, _) = self.project_record(*place, backing);
                    return Ok(collection_view(base, access, *element, target, source));
                }
                (
                    Some(view),
                    Some(StorageShape::FixedArray {
                        element,
                        qualification,
                        length,
                    }),
                ) if view.descriptor_length_operation().is_some() => {
                    let extent = length.literal().ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Expression("fixed-array reference to a symbolic extent"),
                        )
                    })?;
                    let (element, qualification) = (*element, *qualification);
                    let (mut base, _) = self.project_record(*place, backing);
                    // A bare formal carries authority on its slot. Reborrow the
                    // same backing into a descriptor with explicit permission.
                    if matches!(
                        view,
                        StorageShape::ElementView { access: None, .. }
                            | StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                                access: None
                            })
                    ) {
                        if supplied != Some(requested)
                            || !self.matching_slice(view, element, qualification, requested)
                        {
                            return Err(mismatch());
                        }
                        let descriptor = self.context.intern_collection_view_record(
                            element,
                            qualification,
                            requested,
                        );
                        base = collection_view(
                            base,
                            access,
                            element,
                            Some(ValueType::record(descriptor)),
                            source,
                        );
                    } else if !self.matching_slice(view, element, qualification, requested)
                        || supplied.is_some_and(|held| held != requested)
                    {
                        return Err(mismatch());
                    }
                    let reference = self.context.intern_reference_record(
                        self.machine_id,
                        ValueType::record(destination),
                        requested,
                    )?;
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::CollectionFixedArray {
                            base: Box::new(base),
                            extent,
                        },
                        result: Some(ValueType::record(reference)),
                        source,
                    });
                }
                _ => {}
            }
        }
        let result = match target {
            Some(ValueType::Record(record, ..))
                if matches!(shape(record), Some(StorageShape::Reference { .. })) =>
            {
                target
            }
            Some(referent) => Some(ValueType::record(self.context.intern_reference_record(
                self.machine_id,
                referent,
                requested,
            )?)),
            None => None,
        };
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Borrow {
                access,
                place,
                home,
                window,
            },
            result,
            source,
        })
    }

    fn matching_slice(
        &self,
        view: &StorageShape,
        element: StructuralTypeId,
        qualification: Qualification,
        requested: StructuralAccess,
    ) -> bool {
        let same_access = |declared: Option<StructuralAccess>| {
            matches!(
                requested,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            ) && declared.is_none_or(|access| access == requested)
        };
        match view {
            StorageShape::ElementView {
                element: viewed,
                qualification: held,
                access,
            } => *viewed == element && *held == qualification && same_access(*access),
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                same_access(*access)
                    && element_value_type_for_record(self.context, element, qualification)
                        == Some(ValueType::plain(ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                        )))
            }
            _ => false,
        }
    }
}

fn collection_view(
    base: Expression,
    access: ReferenceAccess,
    element: StructuralTypeId,
    result: Option<ValueType>,
    source: SourceOrigin,
) -> Expression {
    Expression {
        call_context: None,
        kind: ExpressionKind::CollectionView {
            base: Box::new(base),
            access,
            element,
            contract: None,
        },
        result,
        source,
    }
}
