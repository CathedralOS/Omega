//! Resolves an array's element type and length once. Array elements stay in
//! their indexed namespace and never get synthetic fields or a nominal schema.
use crate::read::refuse_at;

mod argument_types;
mod extents;

use crate::body::Qualification;
use crate::source_state::SourceTypeApplication;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableIndexedExpression};
use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle};
use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ScalarType, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;
use terminal_psi::ArrayExtent;
use terminal_semantics::CollectionExtent;

use crate::read::authority::Access;
use crate::read::{Program, Slot, places::RecordSource};
use crate::{
    Expression, ExpressionKind, RecordType, SourceOrigin, StorageShape, Unserved, ValueType,
};

fn foreign(machine: MachineId, what: impl Into<String>) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(
            machine,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: what.into(),
        obligation: None,
    }
}

fn reject_unpositioned(
    machine: MachineId,
    what: impl Into<String>,
) -> terminal_check_tables::Refusal {
    crate::reject(
        machine,
        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
        what,
    )
}

// Keeps the scoped type and region identity used by byte views. A bare
// sequence is affine, while a shared borrow is unrestricted.
pub(in crate::read) struct SourceSequenceView {
    pub access: Option<terminal_psi::StructuralAccess>,
    pub identity: String,
    pub domains: Vec<crate::body::DomainInstance>,
}

pub(in crate::read) fn source_sequence_view(
    typed: &crate::source_state::TypedTrees,
    application: &SourceTypeApplication,
    view: &crate::source_state::SourceSliceApplication,
    lexical_owner: SymbolHandle,
    machine: MachineId,
) -> Checked<Option<SourceSequenceView>> {
    let domains = crate::read::bytes::byte_view_domains(typed, &view.referent, machine)?;
    let access = match view.access {
        None => None,
        Some(language_core::ReferenceAccess::Shared) => {
            Some(terminal_psi::StructuralAccess::SharedBorrow)
        }
        Some(language_core::ReferenceAccess::Mutable) => {
            Some(terminal_psi::StructuralAccess::MutableBorrow)
        }
        Some(language_core::ReferenceAccess::WriteOnly) => {
            return Err(reject_unpositioned(machine, "write-only typed sequence"));
        }
    };
    if !domains.is_empty() && access != Some(terminal_psi::StructuralAccess::SharedBorrow) {
        return Ok(None);
    }
    let identity = if access.is_some() {
        let reference = view.reference.reference;
        let retained = typed.type_reference_table.operand_lifetime_owner(reference);
        let owner = if retained.is_valid() {
            retained
        } else {
            lexical_owner
        };
        crate::read::places::reference_lifetime_declared(typed, machine, reference, owner)?;
        view.reference
            .scope
            .carrier_identity_in_region_scope(typed, reference, owner)
            .and_then(|identity| typed.type_identity_text(identity))
    } else {
        typed.type_identity_text(application.type_identity(typed))
    }
    .filter(|identity| !identity.is_empty())
    .ok_or_else(|| {
        foreign(
            machine,
            "sequence has no complete owned type/region identity",
        )
    })?;
    Ok(Some(SourceSequenceView {
        access,
        identity,
        domains,
    }))
}

impl Program<'_> {
    /// Returns the element storage of a plain `u8` fixed array. Domains on the
    /// expression do not alter its storage shape.
    pub(in crate::read) fn byte_array_element(
        &self,
        actual: Option<ValueType>,
    ) -> Option<StructuralTypeId> {
        let Some(ValueType::Record(actual, _, _)) = actual else {
            return None;
        };
        let actual = self.records.get(actual)?;
        let StorageShape::FixedArray {
            element,
            qualification: Qualification::NONE,
            length:
                ArrayExtent::Literal(_) | ArrayExtent::Parameter { .. } | ArrayExtent::Application(_),
        } = actual.shape
        else {
            return None;
        };
        (actual.requires.is_empty() && self.records.get(element).is_some_and(|element|
            element.requires.is_empty() && matches!(element.shape,
                StorageShape::PrimitiveScalar { scalar_type: ScalarType::Integer(integer), qualification: Qualification::NONE }
                    if integer.bits() == Some(8) && integer.sign() == IntegerSign::Unsigned && !integer.is_address())))
            .then_some(element)
    }

    /// Returns `element` if `base` is a fixed array, owned sequence, or
    /// readable view with that exact element type and qualification. Refuses
    /// layout-equal substitutes (`byte_views.md`).
    fn typed_array_element(
        &self,
        base: &Expression,
        element: StructuralTypeId,
        qualification: Qualification,
    ) -> Option<StructuralTypeId> {
        let Some(ValueType::Record(actual, Qualification::NONE, _)) = base.result else {
            return None;
        };
        let actual = self.records.get(actual)?;
        let (stored, stored_qualification) = match actual.shape {
            StorageShape::FixedArray {
                element,
                qualification,
                length:
                    ArrayExtent::Literal(_)
                    | ArrayExtent::Parameter { .. }
                    | ArrayExtent::Application(_),
            }
            | StorageShape::ElementView {
                element,
                qualification,
                access:
                    None
                    | Some(
                        terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow,
                    ),
            } => (element, qualification),
            _ => return None,
        };
        (actual.requires.is_empty() && stored == element && stored_qualification == qualification)
            .then_some(element)
    }

    /// Borrows a range of an array or byte view as a `u8` byte descriptor or a
    /// typed `@[T]` element view (`CollectionView`). Full ranges use the
    /// array's exact length; partial ranges wrap the descriptor in a checked
    /// subslice.
    pub(in crate::read) fn borrowed_array_range(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        argument: ExpressionHandle,
        expected: Option<ValueType>,
        source: SourceOrigin,
        formal_access: Option<language_core::ReferenceAccess>,
    ) -> Checked<Option<Expression>> {
        use language_core::ReferenceAccess;
        use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

        let reject_here = |detail| crate::reject(machine, source, detail);
        // A bare range `items[start..end]` forms a shared view when received as
        // a reference (`expressions.md`), matching `@items[start..end]`. Fixed
        // arrays build a descriptor; byte views use a checked subslice.
        let (target, written_access) = match self.typed.expression_table.borrow_expression(argument)
        {
            Some(borrow) => (borrow.target, borrow.access),
            None => (argument, ReferenceAccess::Shared),
        };
        let Some(indexed) = self.typed.expression_table.indexed_node(target) else {
            return Ok(None);
        };
        let Some(range) = self.typed.expression_table.range_node(indexed.index) else {
            return Ok(None);
        };
        let expected = match expected {
            Some(expected) => expected,
            None => {
                let reference = self
                    .typed
                    .expression_table
                    .constructed_value_type_reference(argument);
                if !self
                    .typed
                    .type_reference_table
                    .contains_type_reference(reference)
                {
                    return Ok(None);
                }
                let Some(view) = self.view_type(machine, reference)? else {
                    return Ok(None);
                };
                view
            }
        };
        let ValueType::Record(mut view, expected_qualification, _) = expected else {
            return Ok(None);
        };
        // Range formation builds a descriptor with the written access; direct
        // mutable parameters pass access separately from the slice type.
        if formal_access == Some(ReferenceAccess::Mutable)
            && matches!(
                self.data_type(machine, view)?.shape,
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None })
                    | StorageShape::ElementView { access: None, .. }
            )
        {
            let reference = self
                .typed
                .expression_table
                .constructed_value_type_reference(argument);
            let Some(ValueType::Record(actual, Qualification::NONE, _)) =
                self.view_type(machine, reference)?
            else {
                return Err(foreign(
                    machine,
                    "array view without its retained source type",
                ));
            };
            if !matches!(
                self.data_type(machine, actual)?.shape,
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }) | StorageShape::ElementView {
                    access: Some(StructuralAccess::MutableBorrow),
                    ..
                }
            ) {
                return Err(crate::reject(
                    machine,
                    source,
                    "the explicit array view lends only immutable access; a mutable parameter cannot grant writable access to that backing",
                ));
            }
            view = actual;
        }
        // Typed views store their element type; byte views use `u8`, checked
        // below.
        let (access, typed_element) = match self.data_type(machine, view)?.shape {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(access),
            }) => (access, None),
            StorageShape::ElementView {
                element,
                qualification,
                access: Some(access),
            } => (access, Some((element, qualification))),
            _ => return Ok(None),
        };
        let requested = match written_access {
            ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
            ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
            ReferenceAccess::WriteOnly => {
                return Err(reject_here("write-only array view formation"));
            }
        };
        if access != requested {
            if requested == StructuralAccess::SharedBorrow
                && access == StructuralAccess::MutableBorrow
            {
                return Err(crate::reject(
                    machine,
                    source,
                    "the explicit array view lends only immutable access; a mutable parameter cannot grant writable access to that backing",
                ));
            }
            // Keep the written access and source type; a call destination
            // cannot rewrite the borrow being created here.
            let reference = self
                .typed
                .expression_table
                .constructed_value_type_reference(argument);
            let Some(ValueType::Record(actual, Qualification::NONE, _)) =
                self.view_type(machine, reference)?
            else {
                return Err(foreign(
                    machine,
                    "array view without its retained source type",
                ));
            };
            if self.data_type(machine, actual)?.shape
                != StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(requested),
                })
            {
                return Err(foreign(
                    machine,
                    "array view differs from its written source type",
                ));
            }
            if typed_element.is_some() {
                return Err(reject_here(
                    "typed array view whose written access differs from its destination",
                ));
            }
            view = actual;
        }
        let backing_access = if written_access == ReferenceAccess::Mutable {
            Access::Write
        } else {
            Access::Borrow
        };
        let mut base = self.place(machine, slots, indexed.collection, None, backing_access)?;
        if let Some((referent, _)) = self.reference_referent(
            machine,
            base.result
                .ok_or_else(|| foreign(machine, "array view without backing storage"))?,
        )? {
            base = Expression {
                call_context: None,
                source: base.source,
                kind: ExpressionKind::Referent(Box::new(base)),
                result: Some(referent),
            };
        }
        let Some(backing_type @ ValueType::Record(backing, _, _)) = base.result else {
            return Err(reject_here("array view without a plain closed u8 array"));
        };
        self.complete_executable_range(machine, target, indexed.collection, &base)?;
        let byte_view = typed_element.is_none() && self.is_readable_byte_view(machine, backing)?;
        let partial = range.start.is_valid() || range.end.is_valid() || range.end_inclusive;
        // Check backing domain predicates regardless of what the destination
        // asks for, so a plain destination cannot drop source requirements.
        let source_predicates = if backing_type.qualification() != Qualification::NONE {
            if typed_element.is_some()
                || !(byte_view || self.byte_array_element(base.result).is_some())
            {
                return Err(reject_here(
                    "qualified range backing is not served byte storage",
                ));
            }
            self.byte_qualification_predicates(machine, backing_type.qualification())?
        } else {
            semantic_vocabulary::ByteSequencePredicateSet::EMPTY
        };
        if expected_qualification != Qualification::NONE {
            if typed_element.is_some() || requested != StructuralAccess::SharedBorrow {
                return Err(reject_here(
                    "qualified range without a shared byte descriptor",
                ));
            }
            let retained = if partial {
                source_predicates.subslice()
            } else {
                source_predicates
            };
            let required = self.byte_qualification_predicates(machine, expected_qualification)?;
            if !retained.implies(required) {
                return Err(reject_here(
                    "range domains not preserved by its actual byte backing",
                ));
            }
        }
        // Build the plain descriptor first, then prove any destination domains
        // on the qualification edge rather than trusting the annotation.
        let present = |reader: &mut Self, expression: Expression| -> Checked<Expression> {
            let Some(ValueType::Record(row, Qualification::NONE, regions)) = expression.result
            else {
                return Err(foreign(machine, "range lost its actual descriptor"));
            };
            if expected_qualification == Qualification::NONE {
                return Ok(expression);
            }
            let result = ValueType::Record(row, expected_qualification, regions);
            let (clauses, stated) =
                reader.record_cast_predicates(machine, expected_qualification, result)?;
            let kind = if clauses.is_empty() {
                ExpressionKind::Requalify(Box::new(expression))
            } else {
                ExpressionKind::Establish {
                    operand: Box::new(expression),
                    clauses,
                    const_values: Vec::new(),
                    stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(
                        stated,
                    ),
                }
            };
            Ok(Expression {
                call_context: None,
                kind,
                result: Some(result),
                source,
            })
        };
        // Shared copyable byte views can be read directly; slicing an
        // exclusive view keeps a live borrow of its backing even for reads.
        if byte_view
            && requested == StructuralAccess::SharedBorrow
            && self.observes_only(machine, base.result)?
            && self.data_type(machine, backing)?.is_copyable()
        {
            self.authorized(machine, backing_type, Access::Read)?;
            let value = self.byte_subslice(machine, slots, base, range, target, source)?;
            return present(self, value).map(Some);
        }
        // Partial ranges of fixed arrays borrow the whole array first (length
        // `N`), then subslice it so `start <= end <= N` is checked like any
        // other subslice (`byte_views.md`).
        let element = match typed_element {
            None if byte_view => {
                let element = self.byte_view_element_type(machine, backing)?;
                let value = self.value_type(machine, element)?;
                self.storage_type(machine, element, value)?
            }
            None => self
                .byte_array_element(base.result)
                .ok_or_else(|| reject_here("array view without a plain closed u8 array"))?,
            Some((element, qualification)) => self
                .typed_array_element(&base, element, qualification)
                .ok_or_else(|| {
                    reject_here("typed array view without a closed array of its exact element")
                })?,
        };
        self.collection_range_selection(machine, target, backing)?;
        let exclusive_element_view = matches!(
            self.data_type(machine, backing)?.shape,
            StorageShape::ElementView {
                access: Some(StructuralAccess::MutableBorrow),
                ..
            }
        );
        self.authorize_array_borrow(
            machine,
            slots,
            &base,
            backing_type,
            written_access,
            !byte_view && !exclusive_element_view,
        )?;
        // A shared typed descriptor already carries the backing loan. As in
        // indexed(), slice that value directly, even when it has no local
        // storage root. The element and its qualification were checked above.
        if typed_element.is_some()
            && requested == StructuralAccess::SharedBorrow
            && self.observes_only(machine, base.result)?
        {
            let value = self.collection_window(machine, slots, base, range, source)?;
            return present(self, value).map(Some);
        }
        let mut regions = self.formed_loan_regions(machine, slots, &base)?;
        if typed_element.is_some() {
            // Reborrowing replaces the outer borrow, keeping only the inner
            // element regions from the existing view.
            let elements = self.collection_element_regions(
                machine,
                backing,
                backing_type.regions(),
                self.direct_element_view_formal(slots, &base),
            )?;
            let mut tuple = self.region_tuple(regions).to_vec();
            tuple.extend_from_slice(self.region_tuple(elements));
            regions = self.intern_regions(tuple);
        }
        // Borrow the collection before evaluating range bounds so a mutable
        // descriptor reborrows its payload instead of moving out of it.
        let result_vt = ValueType::Record(view, Qualification::NONE, regions);
        let view_contract = if !byte_view
            && matches!(
                self.data_type(machine, backing)?.shape,
                StorageShape::FixedArray { .. }
            ) {
            let primitive = if written_access == ReferenceAccess::Mutable {
                language_core::sealed_intrinsics::CollectionPrimitive::ArrayViewMut
            } else {
                language_core::sealed_intrinsics::CollectionPrimitive::ArrayView
            };
            let (_, _, extent) = self.array_element(
                machine,
                crate::read::authority::Opened::constructing(backing),
            )?;
            let target_symbol = self.sealed_collection_declaration(machine, primitive)?;
            Some(Box::new(self.read_collection_contract(
                machine,
                target_symbol,
                primitive,
                backing_type,
                None,
                None,
                Some(result_vt),
                Some(extent),
            )?))
        } else {
            None
        };
        let whole = Expression {
            call_context: None,
            kind: ExpressionKind::CollectionView {
                base: Box::new(base),
                access: written_access,
                element,
                contract: view_contract,
            },
            result: Some(result_vt),
            source,
        };
        let formed = if partial {
            self.collection_window(machine, slots, whole, range, source)?
        } else {
            whole
        };
        present(self, formed).map(Some)
    }

    /// Unwraps the fixed-array backing from a shared borrow, borrowed formal,
    /// or reference; returns `Err(base)` otherwise.
    fn fixed_array_backing(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        base: Expression,
    ) -> Checked<Result<Expression, Expression>> {
        let is_array = |reader: &mut Self, value: Option<ValueType>| -> Checked<bool> {
            Ok(match value {
                Some(ValueType::Record(row, _, _)) => matches!(
                    reader.data_type(machine, row)?.shape,
                    StorageShape::FixedArray { .. }
                ),
                _ => false,
            })
        };
        if let ExpressionKind::Borrow {
            access: language_core::ReferenceAccess::Shared,
            place,
            ..
        } = &base.kind
            && is_array(self, place.result)?
        {
            let ExpressionKind::Borrow { place, .. } = base.kind else {
                unreachable!("matched above");
            };
            return Ok(Ok(*place));
        }
        let crosses_reference = match base.kind {
            ExpressionKind::Slot(slot) => {
                slots.get(slot).is_some_and(|slot| slot.borrowed.is_some())
            }
            ExpressionKind::Referent(_) => true,
            _ => false,
        };
        if crosses_reference && is_array(self, base.result)? {
            return Ok(Ok(base));
        }
        if let Some(value) = base.result
            && let Some((referent, _)) = self.reference_referent(machine, value)?
            && is_array(self, Some(referent))?
        {
            return Ok(Ok(Expression {
                call_context: None,
                source: base.source,
                kind: ExpressionKind::Referent(Box::new(base)),
                result: Some(referent),
            }));
        }
        Ok(Err(base))
    }

    fn authorize_array_borrow(
        &self,
        machine: MachineId,
        slots: &[Slot],
        base: &Expression,
        backing_type: ValueType,
        written_access: language_core::ReferenceAccess,
        requires_writable_binding: bool,
    ) -> Checked<()> {
        use language_core::ReferenceAccess;
        let crossed = self.reference_place_access(machine, slots, base, written_access)?;
        if requires_writable_binding && !crossed && written_access == ReferenceAccess::Mutable {
            // References already cap access; direct array locals must also be
            // mutable here.
            let slot = crate::read::storage_path::root_slot(machine, base, &self.captures)?
                .ok_or_else(|| {
                    crate::reject(
                        machine,
                        base.source,
                        "array view without an existing backing place",
                    )
                })?;
            if slots[slot].borrowed == Some(ReferenceAccess::Shared)
                || slots[slot].borrowed.is_none() && !slots[slot].assignable
            {
                return Err(crate::reject(
                    machine,
                    base.source,
                    "a mutable array view requires exclusive access to writable backing",
                ));
            }
        }
        self.authorized(
            machine,
            backing_type,
            if written_access == ReferenceAccess::Mutable {
                Access::Write
            } else {
                Access::Read
            },
        )?;
        if written_access == ReferenceAccess::Mutable {
            self.written_through(machine, base)?;
        }
        Ok(())
    }

    /// Lowers `@items[start..end] as @T` over a fixed array with literal
    /// bounds into one loan of `items` whose reference starts at
    /// `start` and covers the window's elements. Psi judges that the window's
    /// bytes, offset and alignment fit `T` (recasts.md, "Slices and
    /// fixed-array references": "Both directions preserve storage, lifetime,
    /// and access"). Same-element view conversions use their element-count check in
    /// `view_fixed_array`; a change of element type uses the selected byte footprint.
    pub(in crate::read) fn window_recast(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        cast: &crate::source_state::expression::TableCastExpression,
        expected: ValueType,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use language_core::ReferenceAccess;
        let Some(borrow) = self.typed.expression_table.borrow_expression(cast.value) else {
            return Ok(None);
        };
        let Some(indexed) = self.typed.expression_table.indexed_node(borrow.target) else {
            return Ok(None);
        };
        let Some(range) = self.typed.expression_table.range_node(indexed.index) else {
            return Ok(None);
        };
        if cast.form.recast_access() != Some(borrow.access)
            || borrow.access == ReferenceAccess::WriteOnly
        {
            return Ok(None);
        }
        let backing_access = if borrow.access == ReferenceAccess::Mutable {
            Access::Write
        } else {
            Access::Borrow
        };
        let mut base = self.place(machine, slots, indexed.collection, None, backing_access)?;
        if let Some((referent, _)) = self.reference_referent(
            machine,
            base.result
                .ok_or_else(|| foreign(machine, "window recast without backing storage"))?,
        )? {
            base = Expression {
                call_context: None,
                source: base.source,
                kind: ExpressionKind::Referent(Box::new(base)),
                result: Some(referent),
            };
        }
        let Some(backing @ ValueType::Record(array, _, _)) = base.result else {
            return Ok(None);
        };
        let StorageShape::FixedArray { length, .. } = self.data_type(machine, array)?.shape else {
            return Ok(None);
        };
        self.complete_executable_range(machine, borrow.target, indexed.collection, &base)?;
        self.collection_range_selection(machine, borrow.target, array)?;
        let Some(length) = length.literal() else {
            return Err(refuse_at(
                machine,
                Unserved::Expression("window recast of a symbolic extent"),
            ));
        };
        let count = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"),
        ));
        let literal = |value: u64| Expression {
            call_context: None,
            kind: ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                value,
            ))),
            result: Some(count),
            source,
        };
        let mut endpoint = |handle: ExpressionHandle, default| -> Checked<Expression> {
            if handle.is_valid() {
                self.expression(machine, slots, handle, Some(count))
            } else {
                Ok(literal(default))
            }
        };
        let start = endpoint(range.start, 0)?;
        let end = endpoint(range.end, length)?;
        let window = match (&start.kind, &end.kind) {
            (
                ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(first)),
                ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(last)),
            ) => {
                let start = u64::try_from(*first).map_err(|_| {
                    crate::reject(machine, source, "window recast whose start exceeds u64")
                })?;
                let end = u64::try_from(*last)
                    .ok()
                    .and_then(|end| end.checked_add(u64::from(range.end_inclusive)))
                    .ok_or_else(|| {
                        crate::reject(machine, source, "window recast whose end overflows")
                    })?;
                if start > end || end > length {
                    return Err(crate::reject(
                        machine,
                        source,
                        format!(
                            "the window `{start}..{end}` is not inside the array's {length} elements"
                        ),
                    ));
                }
                crate::body::BorrowWindow::Fixed { start, end }
            }
            _ => {
                if self.byte_array_element(base.result).is_none() {
                    return Err(crate::reject(
                        machine,
                        source,
                        "runtime storage recast requires a fixed byte array",
                    ));
                }
                let start =
                    self.exact_collection_count(machine, start, "noninteger byte window start")?;
                let end =
                    self.exact_collection_count(machine, end, "noninteger byte window end")?;
                let end = if range.end_inclusive {
                    Expression {
                        call_context: None,
                        kind: ExpressionKind::Strict {
                            operation: crate::body::Strict::Add,
                            policy: None,
                            left: Box::new(end),
                            right: Box::new(literal(1)),
                        },
                        result: Some(count),
                        source,
                    }
                } else {
                    end
                };
                crate::body::BorrowWindow::Runtime {
                    start: Box::new(start),
                    end: Box::new(end),
                }
            }
        };
        self.authorize_array_borrow(machine, slots, &base, backing, borrow.access, true)?;
        self.representation_read_authorized(machine, &base)?;
        let value = Expression {
            call_context: None,
            kind: ExpressionKind::Borrow {
                access: borrow.access,
                place: Box::new(base),
                home: None,
                window: Some(window),
            },
            result: None,
            source,
        };
        self.finish_reference_value(machine, slots, value, expected, source)
            .map(Some)
    }

    /// Lowers `window as @[T; N]` and `@items[a..b] as @[T; N]` into a
    /// fixed-array reference whose view length must equal `N`. Returns `None`
    /// for other casts.
    pub(in crate::read) fn view_fixed_array(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        cast: &crate::source_state::expression::TableCastExpression,
        expected: ValueType,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use terminal_psi::StructuralAccess;
        let Some((
            ValueType::Record(array, _, _),
            access @ (StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
        )) = self.reference_referent(machine, expected)?
        else {
            return Ok(None);
        };
        let StorageShape::FixedArray {
            element: array_element,
            length,
            ..
        } = self.data_type(machine, array)?.shape
        else {
            return Ok(None);
        };
        // Treat the operand as a view if it names a view slot or constructs
        // one (for example, a range).
        let named = match self.typed.expression_table.expression(cast.value) {
            ExpressionNode::Name(path) => self
                .slot_of(machine, slots, path)
                .ok()
                .map(|slot| slots[slot].value_type),
            _ => None,
        };
        let view = match named {
            Some(value) => value,
            None => {
                let operand = self
                    .typed
                    .expression_table
                    .constructed_value_type_reference(cast.value);
                if !self
                    .typed
                    .type_reference_table
                    .contains_type_reference(operand)
                {
                    return Ok(None);
                }
                let Some(view) = self.view_type(machine, operand)? else {
                    return Ok(None);
                };
                view
            }
        };
        let ValueType::Record(view_row, _, _) = view else {
            return Ok(None);
        };
        if !matches!(
            self.data_type(machine, view_row)?.shape,
            StorageShape::ElementView { .. }
                | StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                )
        ) {
            return Ok(None);
        }
        // The cast preserves access: shared views yield shared references and
        // mutable views yield mutable ones.
        let same_element = match self.data_type(machine, view_row)?.shape {
            StorageShape::ElementView {
                element,
                qualification: Qualification::NONE,
                access: Some(view_access),
            } if view_access == access => element == array_element,
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(view_access),
            }) if view_access == access => matches!(
                self.data_type(machine, array_element)?.shape,
                StorageShape::PrimitiveScalar {
                    scalar_type: ScalarType::Integer(integer),
                    qualification: Qualification::NONE,
                } if integer == IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid")
            ),
            _ => {
                return Err(crate::reject(
                    machine,
                    source,
                    "fixed-array reference to a view that is not a plain view of the same access",
                ));
            }
        };
        if !same_element {
            if let Some(reference) = self.window_recast(machine, slots, cast, expected, source)? {
                return Ok(Some(reference));
            }
            return Err(crate::reject(
                machine,
                source,
                "fixed-array reference whose element differs from its view's",
            ));
        }
        let Some(extent) = length.literal() else {
            return Err(refuse_at(
                machine,
                Unserved::Expression("fixed-array reference to a symbolic extent"),
            ));
        };
        let base = match self.borrowed_array_range(
            machine,
            slots,
            cast.value,
            Some(view),
            source,
            None,
        )? {
            Some(range) => range,
            None => self.expression(machine, slots, cast.value, Some(view))?,
        };
        let Some(viewed @ ValueType::Record(backing, Qualification::NONE, _)) = base.result else {
            return Err(foreign(
                machine,
                "fixed-array reference without a plain view",
            ));
        };
        if !self.is_borrowed_view(viewed)
            || self.data_type(machine, backing)?.shape != self.data_type(machine, view_row)?.shape
        {
            return Err(foreign(
                machine,
                "fixed-array reference without its shared element view",
            ));
        }
        self.representation_read_authorized(machine, &base)?;
        let loan = self.loan_regions(machine, slots, &base)?;
        let ValueType::Record(reference, qualification, declared) = expected else {
            unreachable!("a reference type is a record")
        };
        let mut regions = self.region_tuple(loan).to_vec();
        regions.extend(self.region_tuple(declared).iter().skip(1).copied());
        let regions = self.intern_regions(regions);
        Ok(Some(Expression {
            kind: ExpressionKind::CollectionFixedArray {
                base: Box::new(base),
                extent,
            },
            result: Some(ValueType::Record(reference, qualification, regions)),
            call_context: None,
            source,
        }))
    }

    /// Reinterprets a shared view or borrowed fixed array as another shared
    /// view; the checker verifies layout, validity, and element count.
    pub(in crate::read) fn collection_recast(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        cast: &crate::source_state::expression::TableCastExpression,
        reference: TypeReferenceHandle,
        target: ValueType,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use language_core::ReferenceAccess;
        use terminal_psi::{ByteSequenceCarrier, StructuralAccess};
        let reject_here = |detail| crate::reject(machine, source, detail);
        if cast.form.recast_access() != Some(ReferenceAccess::Shared) {
            return Err(reject_here(
                "exclusive storage view without establishment and handback evidence",
            ));
        }
        if cast.semantic_domain_symbol.is_valid()
            || !cast.semantic_domain.is_empty()
            || cast.domain != numerics::arithmetic::ArithmeticDomain::Exact
        {
            return Err(reject_here("storage view that also changes a domain"));
        }
        let ValueType::Record(view, Qualification::NONE, _) = target else {
            return Err(reject_here(
                "collection recast without a plain view destination",
            ));
        };
        let element = match self.data_type(machine, view)?.shape {
            StorageShape::ElementView {
                element,
                qualification: Qualification::NONE,
                access: Some(StructuralAccess::SharedBorrow),
            } => element,
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }) => {
                let view = crate::read::source_views::source_view(
                    self.typed,
                    self.storage_source_application(reference),
                    self.lifetime_owner,
                    machine,
                )?
                .ok_or_else(|| foreign(machine, "collection recast lost its byte element"))?;
                if !matches!(
                    view.kind,
                    crate::read::source_views::SourceViewKind::Bytes(_)
                ) {
                    return Err(foreign(
                        machine,
                        "collection recast changed its byte carrier",
                    ));
                }
                let element = view.slice.element.reference;
                let value = self.value_type(machine, element)?;
                self.storage_type(machine, element, value)?
            }
            _ => {
                return Err(reject_here(
                    "collection recast without a shared destination",
                ));
            }
        };
        let base = self.expression(machine, slots, cast.value, None)?;
        // Casting a borrowed fixed array produces a view covering all `N`
        // elements of the same backing.
        let base = match self.fixed_array_backing(machine, slots, base)? {
            Ok(fixed) => {
                let backing = fixed.result.ok_or_else(|| {
                    foreign(machine, "fixed array recast without backing storage")
                })?;
                self.authorized(machine, backing, Access::Read)?;
                self.representation_read_authorized(machine, &fixed)?;
                let regions = self.formed_loan_regions(machine, slots, &fixed)?;
                return Ok(Expression {
                    kind: ExpressionKind::CollectionView {
                        base: Box::new(fixed),
                        access: ReferenceAccess::Shared,
                        element,
                        contract: None,
                    },
                    result: Some(ValueType::Record(view, Qualification::NONE, regions)),
                    call_context: None,
                    source,
                });
            }
            Err(base) => base,
        };
        let Some(viewed @ ValueType::Record(backing, Qualification::NONE, _)) = base.result else {
            return Err(reject_here(
                "collection recast without plain collection backing",
            ));
        };
        if !self.is_borrowed_view(viewed)
            || !matches!(
                self.data_type(machine, backing)?.shape,
                StorageShape::ElementView {
                    qualification: Qualification::NONE,
                    access: Some(StructuralAccess::SharedBorrow),
                    ..
                }
            )
        {
            return Err(reject_here(
                "collection recast without a shared collection descriptor",
            ));
        }
        self.representation_read_authorized(machine, &base)?;
        let regions = self.loan_regions(machine, slots, &base)?;
        Ok(Expression {
            kind: ExpressionKind::CollectionView {
                base: Box::new(base),
                access: ReferenceAccess::Shared,
                element,
                contract: None,
            },
            result: Some(ValueType::Record(view, Qualification::NONE, regions)),
            call_context: None,
            source,
        })
    }

    pub(in crate::read) fn array_literal(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        supplied: arena::HandleSpan<ExpressionHandle>,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let supplied = self.typed.expression_table.expression_handles(supplied);
        // An array literal produces a plain type; a qualified destination then
        // rejects it unless explicitly cast.
        let (array, regions, declared, mut elements, start_index) =
            if let Some(ValueType::Record(array, _, regions)) = expected {
                let (element, qualification, extent) = self
                    .array_element(machine, crate::read::authority::Opened::constructing(array))?;
                // Array values carry their elements' regions (`array_type`).
                let element_regions =
                    self.collection_element_regions(machine, array, regions, false)?;
                let declared = crate::read::places::with_regions(
                    self.storage_value_type(machine, element, qualification)?,
                    element_regions,
                );
                // Reject a literal whose element count differs from the
                // destination's fixed length.
                if let CollectionExtent::Fixed(extent) = extent
                    && u64::try_from(supplied.len()).ok() != Some(extent)
                {
                    return Err(crate::reject(
                        machine,
                        source,
                        format!(
                            "the destination of this array literal expects an array with \
                             {extent} elements but the supplied array has {}",
                            supplied.len()
                        ),
                    ));
                }
                (
                    array,
                    regions,
                    declared,
                    Vec::with_capacity(supplied.len()),
                    0,
                )
            } else {
                let Some(&first_handle) = supplied.first() else {
                    return Err(crate::reject(
                        machine,
                        source,
                        "array literal without a closed contextual type",
                    ));
                };
                let first = self.expression(machine, slots, first_handle, None)?;
                // Without an expected type, `observed` auto-dereferences a
                // reference; keep the reference itself unless source wrote `*`/`$`.
                let first = match first.kind {
                    ExpressionKind::Referent(inner)
                        if !matches!(
                            self.node(machine, first_handle)?,
                            ExpressionNode::Unary(_)
                        ) =>
                    {
                        *inner
                    }
                    _ => first,
                };
                let Some(first_type) = first.result else {
                    return Err(crate::reject(
                        machine,
                        source,
                        "array literal without a closed contextual type",
                    ));
                };
                let (array, regions) = self.inferred_fixed_array_type(
                    machine,
                    first_type,
                    u64::try_from(supplied.len())
                        .map_err(|_| foreign(machine, "array literal extent"))?,
                )?;
                let mut elements = Vec::with_capacity(supplied.len());
                elements.push(first);
                (array, regions, first_type, elements, 1)
            };
        for handle in &supplied[start_index..] {
            let element = self.expression(machine, slots, *handle, Some(declared))?;
            if !self.agrees(element.result, Some(declared)) {
                return Err(self.mistyped(
                    machine,
                    element.source,
                    crate::read::rejections::Destination::ArrayElement,
                    Some(declared),
                    element.result,
                    "array literal element",
                ));
            }
            elements.push(element);
        }
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Array { elements },
            result: Some(ValueType::Record(array, Qualification::NONE, regions)),
            source,
        })
    }

    fn inferred_fixed_array_type(
        &mut self,
        machine: MachineId,
        value: ValueType,
        length: u64,
    ) -> Checked<(StructuralTypeId, crate::body::Regions)> {
        let (element, qualification) = match value {
            ValueType::Record(element, qualification, _) => (element, qualification),
            ValueType::Scalar(scalar, qualification) if qualification.policy.is_none() => {
                (self.plain_scalar_storage(machine, scalar)?, qualification)
            }
            _ => {
                return Err(reject_unpositioned(
                    machine,
                    "array literal without a closed contextual type",
                ));
            }
        };
        let extent = terminal_psi::ArrayExtent::Literal(length);
        if let Some(&(_, _, _, id)) =
            self.fixed_array_records
                .iter()
                .find(|(known_el, known_q, known_len, _)| {
                    *known_el == element && *known_q == qualification && *known_len == extent
                })
        {
            return Ok((id, value.regions()));
        }
        let shape = StorageShape::FixedArray {
            element,
            qualification,
            length: extent,
        };
        let (multiplicity, element_identity) = {
            let data = self.data_type(machine, element)?;
            (data.multiplicity, data.identity.clone())
        };
        let constant_input_owner = self.storage_constant_input_owner(machine, &shape)?;
        let identity = crate::read::places::storage_identity_for_inputs(
            format!("array({element_identity},{length})"),
            constant_input_owner,
        );
        let record_type = RecordType {
            multiplicity,
            cleanup: None,
            identity,
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let source = RecordSource {
            constant_input_owner,
            declaration: SymbolHandle::invalid(),
            cleanup: None,
            application: None,
            region_owner: SymbolHandle::invalid(),
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        };
        let id = self.push_record_row(record_type, source);
        Ok((id, value.regions()))
    }

    pub(in crate::read) fn indexed(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        indexed: &TableIndexedExpression,
        handle: ExpressionHandle,
        expected: Option<ValueType>,
        access: Access,
        element_read: ElementRead,
    ) -> Checked<Expression> {
        let source = SourceOrigin::of(self.typed.expression_table.source_span(handle));
        // A range keeps its operand's backing region; context may supply a
        // shared byte-view hint but never grants mutable access.
        let hint = expected.filter(|value| matches!(value, ValueType::Record(row, _, _)
            if matches!(self.records.get(*row).map(|row| &row.shape), Some(StorageShape::ByteSequence(carrier)) if carrier.is_shared_readable_view())));
        let range = self.typed.expression_table.range_node(indexed.index);
        let hint = range.and(hint);
        let base = self.place(machine, slots, indexed.collection, hint, access)?;
        // Dereference through a domain cast before indexing into its target.
        let base = if matches!(
            self.node(machine, indexed.collection)?,
            ExpressionNode::Cast(_)
        ) {
            self.observed(machine, base, hint)?
        } else {
            base
        };
        let Some(array) = self.opened_place(machine, &base, access)? else {
            return Err(crate::reject(
                machine,
                source,
                "index into non-array storage",
            ));
        };
        let byte_view = self.is_readable_byte_view(machine, array.record())?;
        if let Some(range) = range {
            self.complete_executable_range(machine, handle, indexed.collection, &base)?;
            if byte_view {
                return self.byte_subslice(machine, slots, base, range, handle, source);
            }
            // Only shared typed views can subslice directly here; exclusive
            // views must reborrow through the whole window.
            if matches!(
                self.data_type(machine, array.record())?.shape,
                StorageShape::ElementView {
                    access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    ..
                }
            ) {
                self.collection_range_selection(machine, handle, array.record())?;
                return self.collection_window(machine, slots, base, range, source);
            }
            return Err(crate::reject(
                machine,
                source,
                "range of a collection that is not a shared view",
            ));
        }
        if byte_view {
            return self.byte_element(machine, slots, base, indexed.index, access, source);
        }
        let (element, qualification, extent) = self.array_element(machine, array)?;
        let stored_length = matches!(extent, CollectionExtent::StoredLength);
        // Reading a whole slice element copies it, so the element must be
        // copyable. Field projections copy only the field, and lowering still
        // rejects moving owned values out of borrowed storage.
        if stored_length
            && access == Access::Read
            && element_read == ElementRead::Whole
            && !self.data_type(machine, element)?.is_copyable()
        {
            return Err(crate::reject(
                machine,
                source,
                "copying a slice element requires a copyable element type",
            ));
        }
        let regions = base
            .result
            .map_or(crate::body::Regions::NONE, ValueType::regions);
        let element_regions = self.collection_element_regions(
            machine,
            array.record(),
            regions,
            self.direct_element_view_formal(slots, &base),
        )?;
        let result = crate::read::places::with_regions(
            self.storage_value_type(machine, element, qualification)?,
            element_regions,
        );
        let index_type = IntegerType::new(IntegerSign::Unsigned, 64)
            .map_err(|_| foreign(machine, "u64 index carrier"))?;
        if stored_length {
            let operands = self.collection_index_operand_types(machine, array.record());
            if !crate::source_state::operator::builtin_index_read_is_spelled(
                self.typed,
                self.lifetime_owner,
                handle,
                &operands,
            ) {
                return Err(foreign(
                    machine,
                    "slice index without its selected core operation",
                ));
            }
        }
        let index = self.expression(
            machine,
            slots,
            indexed.index,
            Some(ValueType::Scalar(
                ScalarType::Integer(index_type),
                Qualification::NONE,
            )),
        )?;
        if !matches!(
            index.result,
            Some(ValueType::Scalar(
                ScalarType::Integer(integer),
                Qualification::NONE
            )) if integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
        ) {
            return Err(crate::reject(
                machine,
                source,
                "array index is not a plain fixed integer",
            ));
        }
        let index = if stored_length {
            self.exact_collection_count(
                machine,
                index,
                "slice index that is not a plain fixed integer",
            )?
        } else {
            index
        };
        let index_scalar = index
            .result
            .and_then(ValueType::scalar)
            .ok_or_else(|| foreign(machine, "array index is not a fixed integer"))?;
        let primitive = {
            use language_core::sealed_intrinsics::CollectionPrimitive;
            if stored_length {
                match access {
                    Access::Read => CollectionPrimitive::Read,
                    Access::Borrow => CollectionPrimitive::Borrow,
                    Access::Write | Access::Replace => CollectionPrimitive::Write,
                }
            } else {
                match access {
                    Access::Read => CollectionPrimitive::ReadArray,
                    Access::Borrow => CollectionPrimitive::BorrowArray,
                    Access::Write | Access::Replace => CollectionPrimitive::WriteArray,
                }
            }
        };
        let target_symbol = self.sealed_collection_declaration(machine, primitive)?;
        let collection_type = base
            .result
            .ok_or_else(|| foreign(machine, "indexed base has no type"))?;
        let contract = self.read_collection_contract(
            machine,
            target_symbol,
            primitive,
            collection_type,
            Some(index_scalar),
            Some(result),
            if matches!(access, Access::Write | Access::Replace) {
                None
            } else {
                Some(result)
            },
            Some(extent),
        )?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Index {
                base: Box::new(base),
                index: Box::new(index),
                contract: Box::new(contract),
            },
            result: Some(result),
            source,
        })
    }

    pub(in crate::read) fn array_element(
        &self,
        machine: MachineId,
        array: crate::read::authority::Opened,
    ) -> Checked<(StructuralTypeId, Qualification, CollectionExtent)> {
        match &self.data_type(machine, array.record())?.shape {
            StorageShape::FixedArray {
                element,
                qualification,
                length: ArrayExtent::Literal(length),
            } => Ok((*element, *qualification, CollectionExtent::Fixed(*length))),
            StorageShape::FixedArray {
                element,
                qualification,
                length: ArrayExtent::Parameter { owner, value },
            } => Ok((
                *element,
                *qualification,
                CollectionExtent::Parameter {
                    owner: *owner,
                    value: *value,
                },
            )),
            StorageShape::FixedArray {
                element,
                qualification,
                length: ArrayExtent::Application(application),
            } => Ok((
                *element,
                *qualification,
                CollectionExtent::Application(*application),
            )),
            StorageShape::ElementView {
                element,
                qualification,
                ..
            } => Ok((*element, *qualification, CollectionExtent::StoredLength)),
            _ => Err(reject_unpositioned(
                machine,
                "index or literal of a non-array type",
            )),
        }
    }

    pub(in crate::read) fn storage_value_type(
        &self,
        machine: MachineId,
        storage: StructuralTypeId,
        qualification: Qualification,
    ) -> Checked<ValueType> {
        Ok(match self.data_type(machine, storage)?.shape {
            StorageShape::PrimitiveScalar {
                scalar_type,
                qualification: stored,
            } => ValueType::Scalar(
                scalar_type,
                if stored.is_none() {
                    qualification
                } else {
                    stored
                },
            ),
            _ => ValueType::Record(storage, qualification, crate::body::Regions::NONE),
        })
    }

    /// Registers an `ElementView` type with its element and identity; backing
    /// and lifetimes are checked when views are created and passed.
    pub(in crate::read) fn sequence_type(
        &mut self,
        machine: MachineId,
        view: crate::read::source_views::SourceView,
        formal_access: bool,
    ) -> Checked<ValueType> {
        let crate::read::source_views::SourceViewKind::Elements(SourceSequenceView {
            access,
            identity,
            domains,
        }) = view.kind
        else {
            return Err(foreign(
                machine,
                "element view changed its selected carrier",
            ));
        };
        let mut slice_qualification = Qualification::NONE;
        for domain in domains {
            slice_qualification.domains =
                slice_qualification.domains.with(domain).ok_or_else(|| {
                    reject_unpositioned(machine, "element view in more than four domains")
                })?;
        }
        let application = view.source;
        let reference = application.reference;
        let mut tuple = Vec::new();
        if access.is_some() {
            tuple.push(self.borrowed_view_region(
                machine,
                view.slice.reference.reference,
                self.lifetime_owner,
                &identity,
            )?);
        }
        // Reuse the underlying unborrowed slice's element type instead of
        // re-reading a caller's type parameter as a fresh binder here.
        let (element, qualification, element_regions) = if access.is_some() {
            let value = self.value_type(machine, view.slice.slice.reference)?;
            let ValueType::Record(record, _, _) = value else {
                return Err(foreign(
                    machine,
                    "sequence loan lost its element descriptor",
                ));
            };
            let StorageShape::ElementView {
                element,
                qualification,
                access: None,
            } = self.data_type(machine, record)?.shape
            else {
                return Err(foreign(
                    machine,
                    "sequence loan requires its exact unborrowed slice type",
                ));
            };
            if formal_access && access == Some(terminal_psi::StructuralAccess::MutableBorrow) {
                // A direct mutable slice parameter carries borrow access on
                // the parameter itself rather than inside the slice type.
                tuple.extend_from_slice(self.region_tuple(value.regions()));
                return Ok(ValueType::Record(
                    record,
                    Qualification::NONE,
                    self.intern_regions(tuple),
                ));
            }
            (element, qualification, value.regions())
        } else {
            let mut frames = Vec::new();
            let mut cur_application = application.clone();
            let mut cur_identity = identity.clone();
            let mut cur_element = view.slice.element;
            let lexical_owner = self.lifetime_owner;
            loop {
                let outer = std::mem::replace(&mut self.source_scope, cur_element.scope.clone());
                let next_view = crate::read::source_views::source_view(
                    self.typed,
                    self.storage_source_application(cur_element.reference),
                    lexical_owner,
                    machine,
                );
                let next_view = match next_view {
                    Ok(v) => v,
                    Err(err) => {
                        self.source_scope = outer;
                        for (_, _, _, saved_scope) in frames.into_iter().rev() {
                            self.source_scope = saved_scope;
                        }
                        return Err(err);
                    }
                };
                if let Some(crate::read::source_views::SourceView {
                    source: next_application,
                    slice: next_slice,
                    kind:
                        crate::read::source_views::SourceViewKind::Elements(SourceSequenceView {
                            access: None,
                            identity: next_identity,
                            ..
                        }),
                }) = next_view
                {
                    frames.push((cur_application, cur_identity, cur_element.reference, outer));
                    cur_application = next_application;
                    cur_identity = next_identity;
                    cur_element = next_slice.element;
                    continue;
                }
                let inner_result: Checked<_> = (|| {
                    let value = self.value_type(machine, cur_element.reference)?;
                    let (storage, qualification) =
                        self.collection_element_storage(machine, cur_element.reference, value)?;
                    Ok((storage, qualification, value.regions()))
                })();
                self.source_scope = outer;
                let mut current = match inner_result {
                    Ok(v) => v,
                    Err(err) => {
                        for (.., saved_scope) in frames.into_iter().rev() {
                            self.source_scope = saved_scope;
                        }
                        return Err(err);
                    }
                };
                while let Some((frame_application, frame_identity, frame_el_ref, saved_scope)) =
                    frames.pop()
                {
                    let (el_storage, el_qual, el_regions) = current;
                    let frame_regions = self.intern_regions(self.region_tuple(el_regions).to_vec());
                    let frame_shape = StorageShape::ElementView {
                        element: el_storage,
                        qualification: el_qual,
                        access: None,
                    };
                    let frame_id = if let Some(&(_, _, _, id)) = self
                        .element_view_records
                        .iter()
                        .find(|&&(k_el, k_q, k_acc, _)| {
                            k_el == el_storage && k_q == el_qual && k_acc.is_none()
                        }) {
                        id
                    } else {
                        let c_owner = match self.storage_constant_input_owner(machine, &frame_shape)
                        {
                            Ok(v) => v,
                            Err(err) => {
                                self.source_scope = saved_scope;
                                for (.., s) in frames.into_iter().rev() {
                                    self.source_scope = s;
                                }
                                return Err(err);
                            }
                        };
                        let id_text =
                            crate::read::places::storage_identity_for_inputs(cur_identity, c_owner);
                        let record_type = RecordType {
                            multiplicity: crate::body::source_multiplicity(
                                self.typed
                                    .stored_value_multiplicity(cur_application.reference),
                            ),
                            cleanup: None,
                            identity: id_text,
                            shape: frame_shape,
                            requires: Vec::new(),
                            authored_layout: None,
                            erased: Vec::new(),
                            has_erased_lifetimes: false,
                        };
                        let mut src = physical_source_application(cur_application);
                        src.constant_input_owner = c_owner;
                        src.region_owner = self.lifetime_owner;
                        self.push_record_row(record_type, src)
                    };
                    let frame_val = ValueType::Record(frame_id, Qualification::NONE, frame_regions);
                    let next_current =
                        self.collection_element_storage(machine, frame_el_ref, frame_val);
                    self.source_scope = saved_scope;
                    let (next_storage, next_qual) = match next_current {
                        Ok(v) => v,
                        Err(err) => {
                            for (.., s) in frames.into_iter().rev() {
                                self.source_scope = s;
                            }
                            return Err(err);
                        }
                    };
                    cur_application = frame_application;
                    cur_identity = frame_identity;
                    current = (next_storage, next_qual, frame_val.regions());
                }
                break current;
            }
        };
        tuple.extend_from_slice(self.region_tuple(element_regions));
        let regions = self.intern_regions(tuple);
        let shape = StorageShape::ElementView {
            element,
            qualification,
            access,
        };
        if let Some(&(_, _, _, id)) =
            self.element_view_records
                .iter()
                .find(|&&(known_el, known_q, known_acc, _)| {
                    known_el == element && known_q == qualification && known_acc == access
                })
        {
            self.retain_byte_domains(machine, id, slice_qualification)?;
            return Ok(ValueType::Record(id, slice_qualification, regions));
        }
        let constant_input_owner = self.storage_constant_input_owner(machine, &shape)?;
        let identity =
            crate::read::places::storage_identity_for_inputs(identity, constant_input_owner);
        let record_type = RecordType {
            multiplicity: crate::body::source_multiplicity(
                self.typed.stored_value_multiplicity(reference),
            ),
            cleanup: None,
            identity,
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let mut source = physical_source_application(application);
        source.constant_input_owner = constant_input_owner;
        source.region_owner = self.lifetime_owner;
        let id = self.push_record_row(record_type, source);
        self.retain_byte_domains(machine, id, slice_qualification)?;
        Ok(ValueType::Record(id, slice_qualification, regions))
    }

    /// Builds an unborrowed `[E]` type sharing the `ElementView` row used for
    /// slice literals and compile-time reflection arrays (`[|reflect|::CallableInfo; N]`).
    pub(in crate::read) fn unborrowed_element_sequence_type(
        &mut self,
        machine: MachineId,
        array_reference: TypeReferenceHandle,
        element_reference: TypeReferenceHandle,
    ) -> Checked<ValueType> {
        let value = self.value_type(machine, element_reference)?;
        let (element, qualification) =
            self.collection_element_storage(machine, element_reference, value)?;
        let regions = value.regions();
        let shape = StorageShape::ElementView {
            element,
            qualification,
            access: None,
        };
        if let Some(&(_, _, _, id)) =
            self.element_view_records
                .iter()
                .find(|&&(known_el, known_q, known_acc, _)| {
                    known_el == element && known_q == qualification && known_acc.is_none()
                })
        {
            return Ok(ValueType::Record(id, Qualification::NONE, regions));
        }
        let constant_input_owner = self.storage_constant_input_owner(machine, &shape)?;
        let multiplicity = self.data_type(machine, element)?.multiplicity;
        let identity = crate::read::places::storage_identity_for_inputs(
            format!("[{}]", self.data_type(machine, element)?.identity),
            constant_input_owner,
        );
        let record_type = RecordType {
            multiplicity,
            cleanup: None,
            identity,
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let application = self.storage_source_application(array_reference);
        let mut source = physical_source_application(application);
        source.constant_input_owner = constant_input_owner;
        source.region_owner = self.lifetime_owner;
        let id = self.push_record_row(record_type, source);
        Ok(ValueType::Record(id, Qualification::NONE, regions))
    }

    pub(in crate::read) fn array_type(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        element: TypeReferenceHandle,
        extent: &FixedArrayLength,
    ) -> Checked<ValueType> {
        let length = self.array_extent(machine, reference, extent)?;
        let value = self.value_type(machine, element)?;
        let (element, qualification) = self.collection_element_storage(machine, element, value)?;
        let shape = StorageShape::FixedArray {
            element,
            qualification,
            length,
        };
        if let Some(&(_, _, _, id)) =
            self.fixed_array_records
                .iter()
                .find(|(known_el, known_q, known_len, _)| {
                    *known_el == element && *known_q == qualification && *known_len == length
                })
        {
            return Ok(ValueType::Record(id, Qualification::NONE, value.regions()));
        }
        // Inherit multiplicity from the resolved element type rather than an
        // authored type parameter's default bound.
        let multiplicity = self.data_type(machine, element)?.multiplicity;
        let application = self.storage_source_application(reference);
        let identity = self.storage_identity(machine, &application)?;
        let constant_input_owner = self.storage_constant_input_owner(machine, &shape)?;
        let identity =
            crate::read::places::storage_identity_for_inputs(identity, constant_input_owner);
        let record_type = RecordType {
            multiplicity,
            cleanup: None,
            identity,
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        let mut source = physical_source_application(application);
        source.constant_input_owner = constant_input_owner;
        let id = self.push_record_row(record_type, source);
        // The record row holds the element shape; element regions stay on the
        // `ValueType`, just as for structs.
        Ok(ValueType::Record(id, Qualification::NONE, value.regions()))
    }

    pub(in crate::read) fn collection_element_storage(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        value: ValueType,
    ) -> Checked<(StructuralTypeId, Qualification)> {
        match value {
            ValueType::Record(element, qualification, _) => Ok((element, qualification)),
            ValueType::Scalar(scalar, qualification) if qualification.policy.is_none() => {
                let element = self.storage_type(
                    machine,
                    self.typed
                        .type_reference_table
                        .unconstrained_type_reference(reference),
                    ValueType::plain(scalar),
                )?;
                Ok((element, qualification))
            }
            _ => Ok((
                self.storage_type(machine, reference, value)?,
                Qualification::NONE,
            )),
        }
    }

    pub(in crate::read) fn storage_type(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        value: ValueType,
    ) -> Checked<StructuralTypeId> {
        // Keep full qualifications on scalar elements (e.g. `[u8 in Mark; 4]`),
        // except for `StorageDescription` layout queries which drop domains.
        let (scalar_type, qualification) = match value {
            ValueType::Scalar(scalar, qualification)
                if self.type_purpose
                    == crate::read::storage_metadata::TypePurpose::StorageDescription =>
            {
                (
                    scalar,
                    Qualification {
                        domains: crate::body::DomainSet::EMPTY,
                        ..qualification
                    },
                )
            }
            ValueType::Scalar(scalar, qualification) => (scalar, qualification),
            ValueType::Record(id, Qualification::NONE, _) => return Ok(id),
            ValueType::Record(id, _, _)
                if self.type_purpose
                    == crate::read::storage_metadata::TypePurpose::StorageDescription =>
            {
                return Ok(id);
            }
            ValueType::Record(..) => {
                return Err(refuse_at(
                    machine,
                    Unserved::Type("storage of a record that carries a declared domain"),
                ));
            }
            ValueType::Rigid(_) => {
                return Err(refuse_at(machine, Unserved::Type("rigid array element")));
            }
        };
        if let Some(&(_, _, id)) = self
            .primitive_scalar_records
            .iter()
            .find(|&&(known, prior, _)| known == scalar_type && prior == qualification)
        {
            return Ok(id);
        }
        // Keep active type-parameter substitutions so the row gets the
        // concrete argument's identity.
        let application = self.storage_source_application(reference);
        let identity = self.storage_identity(machine, &application)?;
        let record_type = RecordType {
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity,
            shape: StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        };
        Ok(self.push_record_row(record_type, physical_source_application(application)))
    }

    fn storage_identity(
        &self,
        machine: MachineId,
        application: &SourceTypeApplication,
    ) -> Checked<String> {
        self.typed
            .type_identity_text(application.type_identity(self.typed))
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| foreign(machine, "storage type identity"))
    }

    pub(in crate::read) fn storage_source_application(
        &self,
        reference: TypeReferenceHandle,
    ) -> SourceTypeApplication {
        SourceTypeApplication {
            reference,
            substitutions: Vec::new(),
            scope: self.source_scope.clone(),
        }
    }
}

pub(in crate::read) fn physical_source(reference: TypeReferenceHandle) -> RecordSource {
    physical_source_application(SourceTypeApplication {
        reference,
        ..Default::default()
    })
}

fn physical_source_application(application: SourceTypeApplication) -> RecordSource {
    RecordSource {
        constant_input_owner: None,
        declaration: SymbolHandle::invalid(),
        cleanup: None,
        application: Some(application),
        region_owner: SymbolHandle::invalid(),
        fields: Vec::new(),
        cases: Vec::new(),
        erased: Vec::new(),
    }
}

#[cfg(test)]
mod sequence_source_tests {
    use super::*;
    use crate::source_state::{TypedTrees, name::Identifier, types::TypeReferenceNode};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn a_sequence_cannot_rebind_its_source_or_element_to_equal_width_storage() {
        // Tests typed-metadata rejection directly, not full source checking.
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(root, crate::source_symbols::builtin_type_symbols());
        let unsigned = children
            .handles()
            .nth(
                symbols::BuiltinTypeAtom::Integer(
                    numerics::integer_carrier::FixedInteger::unsigned(32),
                )
                .ordinal(),
            )
            .unwrap();
        let signed = children
            .handles()
            .nth(
                symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::signed(
                    32,
                ))
                .ordinal(),
            )
            .unwrap();
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unsigned = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: unsigned,
            name: Identifier::generated("u32"),
        });
        let signed = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: signed,
            name: Identifier::generated("i32"),
        });
        let first = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: unsigned,
        });
        let second = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: signed,
        });
        let machine = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let Some(ValueType::Record(first_row, _, _)) = program.view_type(machine, first).unwrap()
        else {
            unreachable!()
        };
        let Some(ValueType::Record(second_row, _, _)) = program.view_type(machine, second).unwrap()
        else {
            unreachable!()
        };
        assert_ne!(first_row, second_row);
        assert!(
            program
                .source_record_correspondence(machine)
                .unwrap()
                .is_empty()
        );
        let original = program.records.get(first_row).unwrap().shape.clone();
        let StorageShape::ElementView { element: wrong, .. } =
            program.records.get(second_row).unwrap().shape
        else {
            unreachable!()
        };
        let StorageShape::ElementView { element, .. } =
            &mut program.records.get_mut(first_row).unwrap().shape
        else {
            unreachable!()
        };
        *element = wrong;
        assert!(
            program.source_record_correspondence(machine).is_err(),
            "same geometry is not an element declaration"
        );
        program.records.get_mut(first_row).unwrap().shape = original;
        program
            .record_sources
            .get_mut(first_row)
            .unwrap()
            .application
            .as_mut()
            .unwrap()
            .reference = second;
        assert!(
            program.source_record_correspondence(machine).is_err(),
            "an unrelated retained source cannot relabel the row"
        );
    }

    #[test]
    fn symbolic_extent_recasts_and_qualified_or_rigid_storage_types_refuse_as_unsupported() {
        use crate::body::{DomainInstance, DomainSet};
        use crate::source_state::expression::{
            ExpressionNode, NamePath, TableBorrowExpression, TableCastExpression,
            TableIndexedExpression, TableRangeExpression,
        };
        use language_core::{ReferenceAccess, cast_form::CastForm};
        use numerics::arithmetic::ArithmeticDomain;
        use semantic_vocabulary::ScalarApplicationId;
        use terminal_check_tables::RefusalReason::Unsupported;
        use terminal_check_tables::values::RigidType;
        use terminal_psi::{ArrayExtent, StructuralMultiplicity};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([
                    (SymbolKind::Machine, SymbolNameRef::Static("owner")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("arr")),
                    (SymbolKind::Domain, SymbolNameRef::Static("Mark")),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                    (SymbolKind::Data, SymbolNameRef::Static("Item")),
                ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let owner_sym = handles[handles.len() - 5];
        let arr_param = handles[handles.len() - 4];
        let mark_domain = handles[handles.len() - 3];
        let rigid_param = handles[handles.len() - 2];
        let item_data = handles[handles.len() - 1];
        let u8_sym = handles[symbols::BuiltinTypeAtom::Integer(
            numerics::integer_carrier::FixedInteger::unsigned(8),
        )
        .ordinal()];

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u8_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u8_sym,
            name: Identifier::generated("u8"),
        });
        let slice_u8_ref = typed.type_reference_table.insert(TypeReferenceNode::Slice {
            element_type: u8_ref,
        });
        let arr_name_expr = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("arr")],
            arr_param,
            arr_param,
        ));
        let zero_expr = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(0),
        ));
        let range_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Range(TableRangeExpression {
                    start: zero_expr,
                    end: zero_expr,
                    end_inclusive: false,
                }));
        let indexed_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Indexed(TableIndexedExpression {
                    collection: arr_name_expr,
                    index: range_expr,
                }));
        let borrow_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Borrow(TableBorrowExpression {
                    access: ReferenceAccess::Shared,
                    target: indexed_expr,
                }));
        let cast_node = TableCastExpression {
            value: borrow_expr,
            target_type: slice_u8_ref,
            operand_type: TypeReferenceHandle::invalid(),
            recast_storage_type: TypeReferenceHandle::invalid(),
            result_type: slice_u8_ref,
            target_label: arena::HandleSpan::empty(),
            domain: ArithmeticDomain::Exact,
            semantic_domain: arena::HandleSpan::empty(),
            semantic_domain_arguments: arena::HandleSpan::empty(),
            semantic_domain_symbol: SymbolHandle::invalid(),
            semantic_domain_id: semantic_vocabulary::SemanticDomainId(0),
            form: CastForm::Recast(ReferenceAccess::Shared),
        };

        let item_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: item_data,
            name: Identifier::generated("Item"),
        });
        let mark_id = typed.semantic_domains.intern("Mark");
        let rigid_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: rigid_param,
            name: Identifier::generated("T"),
        });

        let origin = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut program = Program::new(&typed, false);
        let machine = program.reserve_row(owner_sym).unwrap();
        let u8_row = program
            .storage_type(
                machine,
                u8_ref,
                ValueType::plain(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                )),
            )
            .unwrap();
        let open_arr_row = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "[u8; N]".into(),
                shape: StorageShape::FixedArray {
                    element: u8_row,
                    qualification: Qualification::NONE,
                    length: ArrayExtent::Application(ScalarApplicationId::new(1).unwrap()),
                },
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource::default(),
        );
        let slots = [Slot {
            symbol: arr_param,
            value_type: ValueType::record(open_arr_row),
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: Default::default(),
        }];

        // 1. `window_recast` on symbolic extent refuses as Unsupported (line 682).
        let region = program.fresh_region();
        let regions = program.intern_regions(vec![region]);
        let open_ref_row = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "@[u8; N]".into(),
                shape: StorageShape::Reference {
                    referent: open_arr_row,
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                },
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            physical_source(u8_ref),
        );
        let expected_open_ref = ValueType::Record(open_ref_row, Qualification::NONE, regions);
        let recast_err = program
            .window_recast(machine, &slots, &cast_node, expected_open_ref, origin)
            .unwrap_err();
        assert_eq!(recast_err.reason, Unsupported);
        assert_eq!(
            recast_err.detail,
            "expression window recast of a symbolic extent"
        );

        // 2. `view_fixed_array` on symbolic extent refuses as Unsupported (line 884).
        let view_row = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "@[u8]".into(),
                shape: StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    },
                ),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            physical_source(slice_u8_ref),
        );
        let view_slot = [Slot {
            symbol: arr_param,
            value_type: ValueType::Record(view_row, Qualification::NONE, regions),
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: Default::default(),
        }];
        let view_cast = TableCastExpression {
            value: arr_name_expr,
            target_type: slice_u8_ref,
            operand_type: TypeReferenceHandle::invalid(),
            recast_storage_type: TypeReferenceHandle::invalid(),
            result_type: slice_u8_ref,
            target_label: arena::HandleSpan::empty(),
            domain: ArithmeticDomain::Exact,
            semantic_domain: arena::HandleSpan::empty(),
            semantic_domain_arguments: arena::HandleSpan::empty(),
            semantic_domain_symbol: SymbolHandle::invalid(),
            semantic_domain_id: semantic_vocabulary::SemanticDomainId(0),
            form: CastForm::Value,
        };
        let fixed_ref_err = program
            .view_fixed_array(machine, &view_slot, &view_cast, expected_open_ref, origin)
            .unwrap_err();
        assert_eq!(fixed_ref_err.reason, Unsupported);
        assert_eq!(
            fixed_ref_err.detail,
            "expression fixed-array reference to a symbolic extent"
        );

        // 3. `storage_type` on a domain-qualified record refuses as Unsupported (line 1870).
        let item_row = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "Item".into(),
                shape: StorageShape::Record(Vec::new()),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource::default(),
        );
        let mark_qual = Qualification {
            policy: None,
            domains: DomainSet::EMPTY
                .with(DomainInstance {
                    declaration: mark_domain,
                    identity: mark_id,
                })
                .unwrap(),
        };
        let qualified_err = program
            .storage_type(
                machine,
                item_ref,
                ValueType::Record(item_row, mark_qual, Default::default()),
            )
            .unwrap_err();
        assert_eq!(qualified_err.reason, Unsupported);
        assert_eq!(
            qualified_err.detail,
            "type storage of a record that carries a declared domain"
        );

        // 4. `storage_type` on a rigid type parameter refuses as Unsupported (line 1874).
        let rigid_err = program
            .storage_type(machine, rigid_ref, ValueType::Rigid(RigidType(0)))
            .unwrap_err();
        assert_eq!(rigid_err.reason, Unsupported);
        assert_eq!(rigid_err.detail, "type rigid array element");
    }
}

/// Whether an indexed read copies the whole element or only projects a field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum ElementRead {
    Whole,
    Projected,
}
