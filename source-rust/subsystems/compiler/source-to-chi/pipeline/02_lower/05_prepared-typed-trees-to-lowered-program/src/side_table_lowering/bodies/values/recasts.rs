// Support for `bodies`: lowers explicit collection and reference recasts,
// turning array windows into `BorrowWindow` loans and slice/array conversions
// into `CollectionView` or `CollectionFixedArray` expressions.
use super::*;
use crate::body::Qualification;
use crate::lower::places::borrowed_access;
use language_core::ReferenceAccess;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

impl BodyLowerer<'_, '_> {
    pub(super) fn writable_window_backing(&self, mut place: &Expression) -> bool {
        loop {
            match &place.kind {
                ExpressionKind::Slot(slot) => {
                    if let Some(access) = self.scope.borrowed_access(*slot) {
                        return access == ReferenceAccess::Mutable;
                    }
                    if self.scope.is_mutable(*slot) {
                        return true;
                    }
                    return matches!(
                        place.result,
                        Some(ValueType::Record(record, ..))
                            if matches!(
                                self.context.records.get(record).map(|row| &row.shape),
                                Some(
                                    StorageShape::ElementView {
                                        access: Some(StructuralAccess::MutableBorrow),
                                        ..
                                    } | StorageShape::ByteSequence(
                                        ByteSequenceCarrier::BorrowedView {
                                            access: Some(StructuralAccess::MutableBorrow),
                                        } | ByteSequenceCarrier::BoundedView {
                                            access: Some(StructuralAccess::MutableBorrow),
                                            ..
                                        },
                                    ) | StorageShape::Reference {
                                        access: StructuralAccess::MutableBorrow,
                                        ..
                                    }
                                )
                            )
                    );
                }
                ExpressionKind::Field { base, .. }
                | ExpressionKind::Payload { base, .. }
                | ExpressionKind::Index { base, .. } => place = base,
                ExpressionKind::Referent(reference) => {
                    return matches!(reference.result, Some(ValueType::Record(record, ..))
                        if matches!(self.context.records.get(record).map(|row| &row.shape),
                            Some(StorageShape::Reference { access: StructuralAccess::MutableBorrow, .. })));
                }
                _ => return false,
            }
        }
    }

    // A direct representation cast of an array range borrows the selected
    // storage, not the transient slice descriptor. Keep same-element casts
    // on the collection path, where the measured length proves the extent.
    fn storage_window(
        &self,
        operand: ExpressionHandle,
        place: &Expression,
        target: Option<ValueType>,
        access: ReferenceAccess,
        source: SourceOrigin,
    ) -> Checked<Option<crate::body::BorrowWindow>> {
        let ExpressionKind::CollectionSubslice {
            base: view,
            start,
            end,
            ..
        } = &place.kind
        else {
            return Ok(None);
        };
        let ExpressionKind::CollectionView {
            base,
            access: supplied,
            ..
        } = &view.kind
        else {
            return Ok(None);
        };
        let (Some(ValueType::Record(backing, ..)), Some(ValueType::Record(destination, ..))) =
            (base.result, target)
        else {
            return Ok(None);
        };
        let shape = |record| self.context.records.get(record).map(|record| &record.shape);
        let Some(StorageShape::FixedArray {
            element, length, ..
        }) = shape(backing)
        else {
            return Ok(None);
        };
        let valid_destination = matches!(
            shape(destination),
            Some(StorageShape::FixedArray { element: selected, .. }) if selected != element
        ) || matches!(
            shape(destination),
            Some(StorageShape::Record(_) | StorageShape::Sum(_))
        );
        if !valid_destination {
            return Ok(None);
        }
        let expressions = &self.context.syntax.expressions;
        let ExpressionNode::Borrow(borrow) = expressions.expression(operand) else {
            return Ok(None);
        };
        let ExpressionNode::Indexed(indexed) = expressions.expression(borrow.target) else {
            return Ok(None);
        };
        let ExpressionNode::Range(range) = expressions.expression(indexed.index) else {
            return Ok(None);
        };
        let invalid = |reason| crate::reject(self.machine_id, source, reason);
        if *supplied != access || borrow.access != access {
            return Err(invalid(
                "a storage window cast must preserve the borrow access",
            ));
        }
        if access != ReferenceAccess::Shared && !self.writable_window_backing(base) {
            return Err(invalid(
                "an exclusive storage window requires writable backing storage",
            ));
        }
        let Some(length) = length.literal() else {
            return Ok(None);
        };
        let endpoint = |bound: Option<&Expression>, default| match bound.map(|value| &value.kind) {
            None => Some(default),
            Some(ExpressionKind::Integer(IntegerValue::Unsigned(value))) => {
                u64::try_from(*value).ok()
            }
            _ => None,
        };
        let (Some(start), Some(end)) = (
            endpoint(start.as_deref(), 0),
            endpoint(end.as_deref(), length),
        ) else {
            return Ok(None);
        };
        let end = end
            .checked_add(u64::from(range.end_inclusive))
            .filter(|&end| start <= end && end <= length)
            .ok_or_else(|| invalid("recast window is outside the backing array"))?;
        Ok(Some(crate::body::BorrowWindow::Fixed { start, end }))
    }

    // A byte determines truth, but does not establish a domain on the
    // borrowed Boolean. The domain can be checked on the observed value.
    pub(super) fn check_recast_domain(&self, view: &Expression) -> Checked<()> {
        let shape = |record| self.context.records.get(record).map(|row| &row.shape);
        if let ExpressionKind::Borrow { place, .. } = &view.kind
            && let Some(ValueType::Record(reference, ..)) = view.result
            && let Some(StorageShape::Reference { referent, .. }) = shape(reference)
            && let Some(StorageShape::PrimitiveScalar { scalar_type, .. }) = shape(*referent)
            && let Some(stored) = place.result.and_then(ValueType::scalar)
            && matches!(
                terminal_semantics::ScalarRepresentationViewPair::classify(stored, *scalar_type),
                Some(terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { .. })
            )
        {
            return Err(crate::reject(
                self.machine_id,
                view.source,
                "a byte view cannot establish a Boolean domain; check the domain on the value read through the view",
            ));
        }
        Ok(())
    }

    pub(super) fn recast_reference(
        &mut self,
        handle: ExpressionHandle,
        target: Option<ValueType>,
        access: ReferenceAccess,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let operand = self.lower_expression(handle)?;
        let is_unsized_boolean_value = |value_type: Option<ValueType>| -> bool {
            match value_type {
                Some(ValueType::Scalar(ScalarType::UnsizedBoolean, _)) => true,
                Some(ValueType::Record(record, ..)) => match self.context.records.get(record) {
                    Some(record_info) => match record_info.shape {
                        StorageShape::PrimitiveScalar {
                            scalar_type: ScalarType::UnsizedBoolean,
                            ..
                        } => true,
                        StorageShape::Reference { referent, .. } => self
                            .context
                            .records
                            .get(referent)
                            .is_some_and(|referent_info| {
                                matches!(
                                    referent_info.shape,
                                    StorageShape::PrimitiveScalar {
                                        scalar_type: ScalarType::UnsizedBoolean,
                                        ..
                                    }
                                )
                            }),
                        _ => false,
                    },
                    None => false,
                },
                _ => false,
            }
        };
        if is_unsized_boolean_value(operand.result) || is_unsized_boolean_value(target) {
            return Err(Unserved::Expression(
                "computational `bool` is unsized and cannot be used in a raw view or representation recast; use a sized Boolean such as `bool8` or `bool1`",
            )
            .at_machine(self.machine_id));
        }
        let (mut place, home, mut window, explicit) = match operand.kind {
            ExpressionKind::Borrow {
                access,
                place,
                home,
                window,
            } => (
                std::sync::Arc::unwrap_or_clone(place),
                home,
                window,
                Some(access),
            ),
            _ => (operand, None, None, None),
        };
        if let Some(selected) = self.storage_window(handle, &place, target, access, source)? {
            // Move the original place out of the checked window. Its projections
            // and any operations that locate it must be evaluated exactly once.
            let ExpressionKind::CollectionSubslice { base: view, .. } = place.kind else {
                unreachable!("storage_window matched a subslice")
            };
            let ExpressionKind::CollectionView { base, .. } =
                std::sync::Arc::unwrap_or_clone(view).kind
            else {
                unreachable!("storage_window matched an array view")
            };
            place = std::sync::Arc::unwrap_or_clone(base);
            window = Some(selected);
        }
        let requested = borrowed_access(access);
        let shape = |record| self.context.records.get(record).map(|record| &record.shape);
        let target_shape = match target {
            Some(ValueType::Record(destination, ..)) => shape(destination),
            _ => None,
        };
        if window.is_none()
            && let (
                Some(ValueType::Record(source_record, ..)),
                Some(ValueType::Record(destination_record, ..)),
            ) = (place.result, target)
            && source_record != destination_record
        {
            let primitive_of = |elem_id| match shape(elem_id) {
                Some(StorageShape::PrimitiveScalar {
                    scalar_type,
                    qualification,
                }) => Some((*scalar_type, *qualification)),
                _ => None,
            };
            let slice_element = |record_id| match shape(record_id) {
                Some(StorageShape::ElementView {
                    element, access, ..
                }) => primitive_of(*element).map(|(scalar, qual)| (scalar, qual, *access)),
                Some(StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access },
                )) => Some((
                    ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"),
                    ),
                    crate::body::Qualification::NONE,
                    *access,
                )),
                _ => None,
            };
            if let (Some((s1, q1, src_acc)), Some((s2, q2, dst_acc))) = (
                slice_element(source_record),
                slice_element(destination_record),
            ) && s1 == s2
                && q1.policy == q2.policy
                && q1.domains == q2.domains
                && q1.secrecy != q2.secrecy
            {
                let held_access = explicit
                    .or_else(|| match place.kind {
                        ExpressionKind::Slot(slot) => self.scope.borrowed_access(slot),
                        _ => None,
                    })
                    .map(borrowed_access);
                let is_shared_view = requested == StructuralAccess::SharedBorrow
                    && !matches!(src_acc, Some(StructuralAccess::MutableBorrow))
                    && !matches!(dst_acc, Some(StructuralAccess::MutableBorrow))
                    && held_access != Some(StructuralAccess::MutableBorrow);
                if is_shared_view && q1.secrecy.is_public() && q2.secrecy.is_secret() {
                    return Ok(Expression::new(
                        ExpressionKind::ReclassifyStorage(std::sync::Arc::new(place)),
                        target,
                        source,
                    ));
                }
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    if q1.secrecy.is_secret() {
                        "cannot strip secrecy from a slice view with `as`"
                    } else {
                        "cannot reclassify a mutable borrow with `as`"
                    },
                ));
            } else if let (
                Some(StorageShape::Reference {
                    referent: src_ref, ..
                }),
                Some(StorageShape::Reference {
                    referent: dst_ref, ..
                }),
            ) = (shape(source_record), target_shape)
                && src_ref != dst_ref
                && let (Some((_, q1)), Some((_, q2))) =
                    (primitive_of(*src_ref), primitive_of(*dst_ref))
                && q1.secrecy != q2.secrecy
            {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    if q1.secrecy.is_secret() {
                        "cannot strip secrecy through a reference recast"
                    } else if requested == StructuralAccess::MutableBorrow {
                        "cannot reclassify a mutable borrow with `as`"
                    } else {
                        "cannot reclassify a scalar reference with `as`"
                    },
                ));
            }
        }
        if window.is_none()
            && !target_shape.is_some_and(|view| view.descriptor_length_operation().is_some())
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
            // A same-element subslice is already a collection view. Keep
            // its measured length, qualification and access for the fixed
            // extent check below, including when the endpoints are dynamic.
            && !matches!(target_shape, Some(StorageShape::FixedArray {
                element: destination_element, ..
            }) if destination_element == element)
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
                return Err(Unserved::Expression("window recast of a symbolic extent")
                    .at_machine(self.machine_id));
            };
            let count = ValueType::plain(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"),
            ));
            let literal = |value: u64| {
                Expression::new(
                    ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(
                        u128::from(value),
                    )),
                    Some(count),
                    source,
                )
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
            } = std::sync::Arc::unwrap_or_clone(subslice_base).kind
            else {
                unreachable!("matched CollectionView above");
            };
            let start_expression = start
                .map(std::sync::Arc::unwrap_or_clone)
                .unwrap_or_else(|| literal(0));
            let end_expression = end
                .map(std::sync::Arc::unwrap_or_clone)
                .unwrap_or_else(|| literal(length));
            let borrow_window = match (&start_expression.kind, &end_expression.kind) {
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
                        element_value_type_for_record(&self.context, element, qualification)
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
                        start: std::sync::Arc::new(start_expression),
                        end: std::sync::Arc::new(end_expression),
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
            return Ok(Expression::new(
                ExpressionKind::Borrow {
                    access,
                    place: array_base,
                    home: None,
                    window: Some(borrow_window),
                },
                result,
                source,
            ));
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
                    let (base, _) = self.project_record(place, backing);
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
                    let (base, _) = self.project_record(place, backing);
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
                        Unserved::Expression("fixed-array reference to a symbolic extent")
                            .at_machine(self.machine_id)
                    })?;
                    let (element, qualification) = (*element, *qualification);
                    let (mut base, _) = self.project_record(place, backing);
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
                    return Ok(Expression::new(
                        ExpressionKind::CollectionFixedArray {
                            base: std::sync::Arc::new(base),
                            extent,
                        },
                        Some(ValueType::record(reference)),
                        source,
                    ));
                }
                (
                    Some(
                        StorageShape::Opaque
                        | StorageShape::BorrowingOpaque { .. }
                        | StorageShape::Record(..)
                        | StorageShape::Sum(..)
                        | StorageShape::ByteSequence(..)
                        | StorageShape::Reference { .. }
                        | StorageShape::ElementView { .. }
                        | StorageShape::FixedArray { .. }
                        | StorageShape::AtomicCell(..)
                        | StorageShape::PrimitiveScalar { .. },
                    )
                    | None,
                    Some(
                        StorageShape::Opaque
                        | StorageShape::BorrowingOpaque { .. }
                        | StorageShape::Record(..)
                        | StorageShape::Sum(..)
                        | StorageShape::ByteSequence(..)
                        | StorageShape::Reference { .. }
                        | StorageShape::ElementView { .. }
                        | StorageShape::FixedArray { .. }
                        | StorageShape::AtomicCell(..)
                        | StorageShape::PrimitiveScalar { .. },
                    )
                    | None,
                ) => {}
            }
        }
        if window.is_none()
            && requested == StructuralAccess::SharedBorrow
            && let (
                Some(ValueType::Record(backing, backing_qual, backing_regions)),
                Some(ValueType::Record(destination, target_qual, target_regions)),
            ) = (place.result, target)
        {
            let backing_referent = match shape(backing) {
                Some(StorageShape::Reference { referent, .. }) => *referent,
                _ => backing,
            };
            let target_referent = match shape(destination) {
                Some(StorageShape::Reference { referent, .. }) => *referent,
                _ => destination,
            };
            if backing_referent == target_referent
                && backing_qual != target_qual
                && backing_qual.policy == target_qual.policy
                && target_qual.domains.is_subset_of(&backing_qual.domains)
            {
                let referent_backing =
                    ValueType::Record(backing_referent, backing_qual, backing_regions);
                let referent_target =
                    ValueType::Record(target_referent, target_qual, target_regions);
                let descriptor = self.context.intern_reference_record(
                    self.machine_id,
                    referent_backing,
                    StructuralAccess::SharedBorrow,
                )?;
                let (base, _) = if backing != backing_referent {
                    self.project_record(place, backing)
                } else {
                    (place, backing)
                };
                let borrow = Expression::new(
                    ExpressionKind::Borrow {
                        access: ReferenceAccess::Shared,
                        place: std::sync::Arc::new(base),
                        home,
                        window: None,
                    },
                    Some(ValueType::Record(descriptor, backing_qual, backing_regions)),
                    source,
                );
                let parent = Expression::new(
                    ExpressionKind::Requalify(std::sync::Arc::new(borrow)),
                    Some(ValueType::Record(descriptor, target_qual, target_regions)),
                    source,
                );
                let narrowed_place = Expression::new(
                    ExpressionKind::Referent(std::sync::Arc::new(parent)),
                    Some(referent_target),
                    source,
                );
                return Ok(Expression::new(
                    ExpressionKind::Borrow {
                        access: ReferenceAccess::Shared,
                        place: std::sync::Arc::new(narrowed_place),
                        home: None,
                        window: None,
                    },
                    Some(referent_target),
                    source,
                ));
            }
        }
        let result = match target {
            Some(ValueType::Record(record, ..))
                if matches!(shape(record), Some(StorageShape::Reference { .. })) =>
            {
                target
            }
            Some(referent) => {
                let reference_record =
                    self.context
                        .intern_reference_record(self.machine_id, referent, requested)?;
                let reference_regions = match referent {
                    ValueType::Record(_, _, regions) => regions,
                    _ => Default::default(),
                };
                Some(ValueType::Record(
                    reference_record,
                    referent.qualification(),
                    reference_regions,
                ))
            }
            None => None,
        };
        Ok(Expression::new(
            ExpressionKind::Borrow {
                access,
                place: std::sync::Arc::new(place),
                home,
                window,
            },
            result,
            source,
        ))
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
                    && element_value_type_for_record(&self.context, element, qualification)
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
    Expression::new(
        ExpressionKind::CollectionView {
            base: std::sync::Arc::new(base),
            access,
            element,
            contract: None,
        },
        result,
        source,
    )
}
