use super::*;

impl<'t> Program<'t> {
    /// Whether a value of this type lends observation only: a shared
    /// reference, or a shared view of bytes or elements.
    pub(in crate::read) fn observes_only(
        &self,
        id: MachineId,
        value_type: Option<ValueType>,
    ) -> Checked<bool> {
        use crate::StorageShape;
        use terminal_psi::{ByteSequenceCarrier, StructuralAccess};
        let Some(ValueType::Record(row, _, _)) = value_type else {
            return Ok(false);
        };
        Ok(matches!(
            self.data_type(id, row)?.shape,
            StorageShape::Reference {
                access: StructuralAccess::SharedBorrow,
                ..
            } | StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }) | StorageShape::ElementView {
                access: Some(StructuralAccess::SharedBorrow),
                ..
            }
        ))
    }

    /// The argument for a borrowed formal: `@place` or `@mutable place`, or a
    /// borrowed formal of this machine named whole, which lends its
    /// referent on (a reborrow). The place is a slot or a field path
    /// beneath one. ownership.md, "Owned local mutability": "modifying an
    /// established ordinary local's owned storage requires a `mutable` binding.
    /// This covers ... formation of `@mutable` or `@write` loans to those
    /// places. A callee cannot grant writable access that the caller's place
    /// lacks."
    pub(in crate::read) fn lent(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        argument: ExpressionHandle,
        formal: &crate::body::Borrowed,
        expected: ValueType,
    ) -> Checked<(Expression, String)> {
        self.lent_from(id, slots, argument, None, formal, expected, true)
    }

    /// `lent`, where an explicit borrow `argument` lends `beneath` in place
    /// of its own target: `@(text as +D)` lends `text`, and the caller
    /// qualifies the reference it forms (`borrow_value`).
    #[allow(clippy::too_many_arguments)]
    pub(in crate::read) fn lent_from(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        argument: ExpressionHandle,
        beneath: Option<ExpressionHandle>,
        formal: &crate::body::Borrowed,
        expected: ValueType,
        materialize_recast: bool,
    ) -> Checked<(Expression, String)> {
        let source = SourceOrigin::of(self.typed.expression_table.source_span(argument));
        if formal.referent == crate::body::BorrowedReferent::Slice
            && let Some(view) = self.borrowed_array_range(
                id,
                slots,
                argument,
                Some(expected),
                source,
                Some(formal.access),
            )?
        {
            return Ok((
                Expression {
                    call_context: None,
                    result: view.result,
                    kind: ExpressionKind::Borrow {
                        access: formal.access,
                        place: Box::new(view),
                        home: None,
                        window: None,
                    },
                    source,
                },
                self.typed.expression_table.display_name(argument),
            ));
        }
        let node = self.node(id, argument)?;
        if matches!(node, ExpressionNode::String(_)) && formal.access != ReferenceAccess::Shared {
            return Err(crate::reject(
                id,
                source,
                "byte literal cannot lend mutable storage",
            ));
        }
        // Evaluate the supplied value once. A reference descriptor carries
        // the permission to cross into its backing, whether it came from a
        // binding, a field or another helper call. A shared parameter can
        // also lend an owned place of the declared referent type.
        let (operand, mut access, mut explicit) = match node {
            ExpressionNode::Borrow(borrow) => {
                (beneath.unwrap_or(borrow.target), borrow.access, true)
            }
            _ => (argument, formal.access, false),
        };
        if explicit {
            self.require_borrow_layers(id, argument, expected, source)?;
        }
        // A nested borrowed parameter lends a slot whose contents are themselves
        // a reference. Forwarding an existing loan crosses its outer layer once.
        let forwards_slot = !explicit
            && formal.referent == crate::body::BorrowedReferent::Value
            && self.reference_referent(id, expected)?.is_some()
            && !matches!(self.node(id, operand)?, ExpressionNode::Cast(cast) if cast.form.is_recast());
        // Forwarding an erased formal keeps using its proof values. A runtime
        // read of the same name would demand an address that does not exist.
        let erased_forward = if !explicit
            && !formal.proof_fields.is_empty()
            && let ExpressionNode::Name(path) = self.node(id, operand)?
        {
            slots.iter().position(|slot| {
                slot.symbol == path.symbol
                    && slot.erased
                    && slot.borrowed == Some(ReferenceAccess::Shared)
            })
        } else {
            None
        };
        // A recast forms its written reference presentation over the same
        // captured storage. Its source still runs once and keeps its type.
        let (mut place, presentation) = match self.node(id, operand)? {
            _ if let Some(slot) = erased_forward => (
                Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(slot),
                    result: Some(slots[slot].value_type),
                    source,
                },
                None,
            ),
            // `view as @[T]` given to a slice formal is the re-view of an
            // existing view; it passes on like any other view value.
            ExpressionNode::Cast(cast)
                if cast.form.is_recast()
                    && formal.referent == crate::body::BorrowedReferent::Slice
                    && !explicit =>
            {
                (self.expression(id, slots, operand, Some(expected))?, None)
            }
            ExpressionNode::Cast(cast) if cast.form.is_recast() => {
                if !matches!(
                    access,
                    ReferenceAccess::Shared | ReferenceAccess::Mutable | ReferenceAccess::WriteOnly
                ) || cast.form.recast_access() != Some(access)
                {
                    return Err(crate::reject(
                        id,
                        source,
                        "exclusive storage view without establishment and handback evidence",
                    ));
                }
                let presentation = self.value_type(id, cast.target_type)?;
                let qualification = presentation.qualification();
                if cast.domain != numerics::arithmetic::ArithmeticDomain::Exact
                    || qualification.policy.is_some()
                {
                    return Err(crate::reject(
                        id,
                        source,
                        "storage view with an arithmetic policy",
                    ));
                }
                if cast.semantic_domain_symbol.is_valid() || !cast.semantic_domain.is_empty() {
                    let selected = crate::body::DomainInstance {
                        declaration: cast.semantic_domain_symbol,
                        identity: cast.semantic_domain_id,
                    };
                    if !qualification.domains.contains(selected) {
                        return Err(identity(id, "storage view target lost its selected domain"));
                    }
                }
                if !self.same_type(Some(presentation), expected) {
                    return Err(self.mistyped(
                        id,
                        source,
                        crate::read::rejections::Destination::Parameter,
                        Some(expected),
                        Some(presentation),
                        "storage view target differs from its borrowed destination",
                    ));
                }
                if cast.result_type.is_valid()
                    && self.value_type(id, cast.result_type)? != presentation
                {
                    return Err(identity(
                        id,
                        "storage view has another retained result type",
                    ));
                }
                let source_place = match self.node(id, cast.value)? {
                    ExpressionNode::Borrow(borrow) if borrow.access == access => {
                        explicit = true;
                        self.place(
                            id,
                            slots,
                            borrow.target,
                            None,
                            if access == ReferenceAccess::Shared {
                                Access::Borrow
                            } else {
                                Access::Write
                            },
                        )?
                    }
                    _ => self.expression(id, slots, cast.value, None)?,
                };
                (source_place, Some(presentation))
            }
            _ if forwards_slot => {
                let place = self.referenced_place(id, slots, operand, source)?.ok_or_else(||
                    crate::reject(id, source, "a borrowed parameter needs an existing reference or an explicit loan of a place"))?;
                (place, None)
            }
            _ => {
                let retain_descriptor = if explicit {
                    self.reference_referent(id, expected)?.is_some()
                } else {
                    formal.access == ReferenceAccess::Shared && self.is_borrowed_view(expected)
                };
                let anonymous_producer = Self::produces_borrow_temporary(self.node(id, operand)?);
                let place = self.place(
                    id,
                    slots,
                    operand,
                    (retain_descriptor || anonymous_producer).then_some(expected),
                    if access == ReferenceAccess::Shared {
                        Access::Borrow
                    } else {
                        Access::Write
                    },
                )?;
                (place, None)
            }
        };
        // A write-only loan cannot supply observation to its callee, even
        // when the caller's own source place holds stronger access.
        if explicit
            && access == ReferenceAccess::WriteOnly
            && formal.access != ReferenceAccess::WriteOnly
        {
            return Err(crate::reject(
                id,
                source,
                "the caller lends write-only access to this argument and its parameter requires \
                 readable access: a callee cannot read through a write-only loan",
            ));
        }
        // ownership.md, "Borrows and aliases": `@T` grants "Shared
        // observation under its loan contract", and "A callee cannot grant
        // writable access that the caller's place lacks." So an argument
        // that lends observation only is wrong for a formal that writes, in
        // every program: an explicit `@place`, or a value that is itself a
        // shared reference or a shared view.
        if formal.access != ReferenceAccess::Shared
            && if explicit {
                access == ReferenceAccess::Shared
            } else {
                self.observes_only(id, place.result)?
                    || matches!(
                        place.kind,
                        ExpressionKind::Slot(slot)
                            if slots[slot].borrowed == Some(ReferenceAccess::Shared)
                    )
            }
        {
            return Err(crate::reject(
                id,
                source,
                "the caller lends only immutable access to this argument and its parameter \
                 writes through it: a callee cannot grant writable access that the caller's \
                 place lacks",
            ));
        }
        // loans.md, "Reborrow lineage and access": a Mutable parent may
        // form a Shared child, "Freeze mutation until the complete shared
        // cohort ends; restore once." So `@mutable place` given to a `@T`
        // parameter is the exclusive loan the program wrote, lent on for
        // observation: the place must admit that exclusive loan (every
        // check below is made at the written access), and the callee
        // receives a shared child of that formation. Both loans remain in
        // the lowered form, so the checker judges the actual formation and
        // its complete descendant lifetime against existing cohorts.
        let attenuated = explicit
            && access == ReferenceAccess::Mutable
            && formal.access == ReferenceAccess::Shared;
        if !access.forms(formal.access) {
            return Err(crate::reject(
                id,
                source,
                "borrow whose access differs from its formal's",
            ));
        }
        // An existing view already carries its backing; an owned array still
        // needs an explicit loan. Test the actual value, not the expected view.
        if formal.referent == crate::body::BorrowedReferent::Slice
            && !explicit
            && place
                .result
                .is_some_and(|actual| self.is_borrowed_view(actual))
        {
            return Ok((
                Expression {
                    call_context: None,
                    result: place.result,
                    kind: ExpressionKind::Borrow {
                        access: formal.access,
                        place: Box::new(place),
                        home: None,
                        window: None,
                    },
                    source,
                },
                self.typed.expression_table.display_name(argument),
            ));
        }
        // An explicit borrow can lend the reference slot itself. Keep that
        // layer when the formal's referent is the stored reference type.
        if let Some(value_type) = place.result
            && let Some((referent, _)) = self.reference_referent(id, value_type)?
            && !forwards_slot
            && (!explicit || !self.same_type(Some(value_type), expected))
        {
            if matches!(
                &place.kind,
                ExpressionKind::Borrow {
                    access: ref_access,
                    place: inner,
                    home: None,
                    window: None,
                } if ref_access.forms(formal.access) && self.same_type(inner.result, referent)
            ) {
                let ExpressionKind::Borrow {
                    access: ref_access,
                    place: inner,
                    ..
                } = place.kind
                else {
                    unreachable!();
                };
                access = ref_access;
                explicit = true;
                place = *inner;
            } else {
                place = Expression {
                    call_context: None,
                    source: place.source,
                    kind: ExpressionKind::Referent(Box::new(place)),
                    result: Some(referent),
                };
            }
        }
        if let Some(presentation) = presentation {
            let Some(backing) = place.result else {
                return Err(identity(id, "storage view without a referent"));
            };
            let actual = backing.qualification();
            let shown = presentation.qualification();
            if !actual.is_none() || !shown.is_none() {
                if !self.same_type(backing.qualified(shown), presentation)
                    || actual.policy != shown.policy
                    || !shown.domains.is_subset_of(&actual.domains)
                {
                    return Err(crate::reject(
                        id,
                        source,
                        if access == ReferenceAccess::Shared {
                            "shared storage view requires an established domain on the same carrier"
                        } else {
                            "exclusive storage view without establishment and handback evidence"
                        },
                    ));
                }
                // A weaker loan can forget displayed domains on the same
                // carrier. Retain every access or custody obligation of the
                // original place across the call; exclusive handback of the
                // dropped domains is checked against the callee's contract.
                for domain in actual
                    .domains
                    .members()
                    .filter(|d| !shown.domains.contains(*d))
                {
                    self.domain_removal(id, domain, backing, source)?;
                }
            } else if matches!(access, ReferenceAccess::Shared | ReferenceAccess::Mutable) {
                self.representation_read_authorized(id, &place)?;
            }
            // A record view declares only its new referent. Register the
            // inline field's original carrier for geometry and handback,
            // even when no other loan mentions that scalar type.
            if matches!(
                place.kind,
                ExpressionKind::Field { .. } | ExpressionKind::Payload { .. }
            ) && matches!(presentation, ValueType::Record(..))
                && let Some(scalar) = backing.scalar()
                && Self::has_builtin_scalar_storage(scalar)
            {
                self.plain_scalar_storage(id, scalar)?;
            }
        }
        let crossed = self.reference_place_access(id, slots, &place, access)?;
        let root = crate::read::storage_path::root(id, &place, &self.captures)?;
        let slot = match root.kind {
            ExpressionKind::Slot(slot) => Some(slot),
            _ => None,
        };
        if !crossed {
            if let Some(slot) = slot {
                let lender = &slots[slot];
                if !explicit
                    && lender.borrowed.is_none()
                    && !(formal.access == ReferenceAccess::Shared
                        && formal.referent == crate::body::BorrowedReferent::Value
                        && self.same_type(place.result, expected))
                {
                    if formal.referent == crate::body::BorrowedReferent::Slice
                        && let Some(actual) = place.result
                        && let Some(rejection) = self.fixed_array_slice_rejection(
                            id,
                            place.source,
                            expected,
                            actual,
                            Some(formal.access),
                        )
                    {
                        return Err(rejection);
                    }
                    return Err(crate::reject(
                        id,
                        source,
                        "argument for a borrowed formal that is not a borrow",
                    ));
                }
                if access.is_exclusive() && lender.borrowed.is_none() && !lender.assignable {
                    return Err(crate::reject(
                        id,
                        source,
                        "exclusive loan of an immutable binding",
                    ));
                }
            } else if crate::read::storage_path::names_storage(&place) {
                // A match arm borrows its saved subject at the original projection.
                if !explicit
                    && !(formal.access == ReferenceAccess::Shared
                        && formal.referent == crate::body::BorrowedReferent::Value
                        && self.same_type(place.result, expected))
                {
                    return Err(crate::reject(
                        id,
                        source,
                        "argument for a borrowed formal that is not a borrow",
                    ));
                }
            } else {
                // A reference produced here (including the inner @ in @@x) or a
                // fresh owned structural value (such as `@make_choice()` or
                // `@Keeper { ... }`) has its own owned storage. Borrowing that
                // complete value gives it an invocation-owned home, with the
                // normal temporary lifetime.
                let is_root = std::ptr::eq(root, &place);
                let temporary_reference = self.reference_referent(id, expected)?.is_some();
                let temporary_structural = matches!(
                    place.kind,
                    ExpressionKind::Call { .. }
                        | ExpressionKind::Record { .. }
                        | ExpressionKind::Case { .. }
                ) && matches!(place.result, Some(ValueType::Record(..)));
                if !explicit
                    || !is_root
                    || (!temporary_reference && !temporary_structural)
                    || !self.same_type(place.result, expected)
                {
                    return Err(crate::reject(
                        id,
                        source,
                        "borrow of a value that is not a place",
                    ));
                }
                place = Expression {
                    call_context: None,
                    source: place.source,
                    result: place.result,
                    kind: ExpressionKind::OwnedTemporary {
                        occurrence: operand.into(),
                        value: Box::new(place),
                        scalar_home: None,
                    },
                };
            }
        }
        let lender_text = self.typed.expression_table.display_name(argument);
        // An exclusive loan of a field hands its holder a write inside
        // every value the path goes through.
        if access != ReferenceAccess::Shared {
            self.written_through(id, &place)?;
        }
        // A scalar local that is an SSA value here gets a home for the loan;
        // its type identity comes from the actual lender. A representation
        // view must not give the backing the destination's different type.
        let mut home = match (&place.kind, slot.and_then(|slot| slots.get(slot))) {
            (ExpressionKind::Slot(_), Some(lender))
                if matches!(lender.value_type, ValueType::Scalar(..)) && !lender.homed =>
            {
                let scalar = lender
                    .value_type
                    .scalar()
                    .ok_or_else(|| identity(id, "scalar lender without its carrier"))?;
                let storage = if Self::has_builtin_scalar_storage(scalar) {
                    self.plain_scalar_storage(id, scalar)?
                } else {
                    let owner =
                        *terminal_check_tables::row(&self.symbols, id, id, Construct::Machine)?;
                    let (_, state) = self.declaration(id, owner)?;
                    let declared = self
                        .typed
                        .declared_binding_type_by_symbol(state, lender.symbol);
                    self.scalar_storage_for_reference(id, scalar, declared)?
                };
                Some(self.data_type(id, storage)?.identity.clone())
            }
            _ => None,
        };
        let weaker_view = presentation.filter(|shown| {
            place
                .result
                .is_some_and(|backing| backing.qualification() != shown.qualification())
        });
        let recast_view = presentation.filter(|shown| {
            materialize_recast
                && weaker_view.is_none()
                && place
                    .result
                    .is_some_and(|backing| !self.same_type(Some(backing), *shown))
        });
        if attenuated || weaker_view.is_some() || recast_view.is_some() {
            let reference = self
                .typed
                .expression_table
                .constructed_value_type_reference(argument);
            if !self
                .typed
                .type_reference_table
                .contains_type_reference(reference)
            {
                return Err(identity(
                    id,
                    "loan formation without its retained reference type",
                ));
            }
            let formed = self.local_type(id, reference)?;
            let Some((referent, reference_access)) = self.reference_referent(id, formed)? else {
                return Err(identity(
                    id,
                    "loan formation without its actual reference type",
                ));
            };
            let Some(backing) = place.result else {
                return Err(identity(id, "loan formation without its backing"));
            };
            let backing_qualification = backing.qualification();
            let formed = if weaker_view.is_some() {
                let expected_access = crate::lower::places::borrowed_access(access);
                if reference_access != expected_access
                    || !self.same_type(referent.qualified(backing_qualification), backing)
                {
                    return Err(identity(
                        id,
                        "storage view changes its captured referent type or access",
                    ));
                }
                formed
                    .qualified(backing_qualification)
                    .ok_or_else(|| identity(id, "storage view without its backing type"))?
            } else if let Some(shown) = recast_view {
                let expected_access = crate::lower::places::borrowed_access(access);
                if reference_access != expected_access || !self.same_type(Some(referent), shown) {
                    return Err(identity(
                        id,
                        "storage view changes its captured referent type or access",
                    ));
                }
                formed
            } else {
                if reference_access != StructuralAccess::MutableBorrow
                    || !self.same_type(Some(backing), referent)
                {
                    return Err(identity(
                        id,
                        "exclusive formation changes its captured referent type",
                    ));
                }
                formed
            };
            let result = recast_view.or(place.result);
            let value = Expression {
                call_context: None,
                result,
                kind: ExpressionKind::Borrow {
                    access,
                    place: Box::new(place),
                    home: home.take(),
                    window: None,
                },
                source,
            };
            let parent = self.finish_reference_value(id, slots, value, formed, source)?;
            // Erase facts on a shared descriptor. The successor then lends its
            // referent, while the original place keeps its full memberships.
            let (parent, result) = if let Some(shown) = weaker_view {
                (
                    Expression {
                        call_context: None,
                        result: parent
                            .result
                            .and_then(|ty| ty.qualified(shown.qualification())),
                        kind: ExpressionKind::Requalify(Box::new(parent)),
                        source,
                    },
                    Some(shown),
                )
            } else {
                (parent, result)
            };
            place = Expression {
                call_context: None,
                result,
                kind: ExpressionKind::Referent(Box::new(parent)),
                source,
            };
        }
        Ok((
            Expression {
                call_context: None,
                result: presentation.or(place.result),
                kind: ExpressionKind::Borrow {
                    access: formal.access,
                    place: Box::new(place),
                    home,
                    window: None,
                },
                source,
            },
            lender_text,
        ))
    }

    /// A slice lend presents the backing with the formal's access. The
    /// captured place and its producer retain the actual descriptor type and
    /// loan. Other geometry still requires exact correspondence.
    pub(in crate::read) fn borrowed_argument_type(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        lent: &Expression,
        expected: ValueType,
        formal: &crate::body::Borrowed,
    ) -> Checked<Option<ValueType>> {
        use crate::StorageShape;
        use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

        let actual = lent.result;
        let (
            Some(ValueType::Record(actual_row, qualification, regions)),
            ValueType::Record(expected_row, _, _),
        ) = (actual, expected)
        else {
            return Ok(actual);
        };
        let (actual_access, expected_access) = match (
            &self.data_type(machine, actual_row)?.shape,
            &self.data_type(machine, expected_row)?.shape,
        ) {
            (
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: actual }),
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: expected }),
            ) => (*actual, *expected),
            (
                StorageShape::ElementView {
                    element: left,
                    qualification: left_qualification,
                    access: actual,
                },
                StorageShape::ElementView {
                    element: right,
                    qualification: right_qualification,
                    access: expected,
                },
            ) if left == right && left_qualification == right_qualification => (*actual, *expected),
            _ => return Ok(actual),
        };
        let lends_mutable_backing = formal.referent == crate::body::BorrowedReferent::Slice
            && formal.access == ReferenceAccess::Mutable
            && expected_access.is_none()
            && actual_access == Some(StructuralAccess::MutableBorrow);
        let lends_for_observation = formal.access == ReferenceAccess::Shared
            && matches!(actual_access, None | Some(StructuralAccess::MutableBorrow))
            && expected_access == Some(StructuralAccess::SharedBorrow);
        // A shared loan of the direct formal may observe its descriptor.
        // Only that formal supplies the inner mutable access it describes.
        let observes_mutable_formal = formal.access == ReferenceAccess::Shared
            && actual_access.is_none()
            && expected_access == Some(StructuralAccess::MutableBorrow)
            && matches!(
                &lent.kind,
                ExpressionKind::Borrow { place, .. }
                    if matches!(place.kind, ExpressionKind::Slot(slot)
                        if slots.get(slot).and_then(|slot| slot.borrowed) == Some(ReferenceAccess::Mutable))
            );
        if !lends_mutable_backing && !lends_for_observation && !observes_mutable_formal {
            return Ok(actual);
        }
        let presented = ValueType::Record(expected_row, qualification, regions);
        Ok(if self.same_type(Some(presented), expected) {
            Some(presented)
        } else {
            actual
        })
    }
}

/// Arguments run left to right. A scalar is already a value when the next
/// argument starts, and an owned record has already been copied or moved to
/// its argument home. Only earlier loans can conflict with either evaluation.
/// A loan that escapes in a descriptor still refers to its original backing.
///
/// Storage is judged by field path, not by root (AGENTS.md rule 3), with
/// the checker's own relation (`place_paths::may_overlap`, which
/// `places::overlap` uses): two different fields of one record are disjoint, and every
/// other pair of paths below one root may share storage. So `fs.a` does not
/// touch a loan of `fs.b`, but does touch a loan of `fs` or of `fs.a.c`.
/// An index selects a runtime element, so a path stops at its first index.
///
/// A shared loan only forbids changing the lent storage (ownership.md,
/// "Borrows and aliases": "Shared loans may duplicate or reborrow, while
/// exclusive loans must not overlap incompatibly"). A read beside it is
/// harmless, and so is a nested call's shared loan of the same storage
/// (`f(g(@a), @a)`). A mutable loan conflicts with any use of overlapping
/// storage, and so does a whole non-scalar slot that is not a shared
/// reference, because using it moves or reborrows its value.
///
/// A place that holds a byte view lends none of its binding's storage: the
/// callee is given the view, whose bytes are elsewhere. lifetimes.md: "The
/// result carries loans into the original backing, not a borrow of the
/// caller's private carrier storage." `holds_view` says which places do;
/// `shared_reference` says which slots hold shared references, and
/// `field_identity` names the field a record type has at a position.
pub(super) fn lent_storage_is_untouched<'a>(
    id: MachineId,
    arguments: &'a [Expression],
    captures: &'a [(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        Expression,
    )],
    holds_view: impl Fn(&Expression) -> bool,
    owned_record: impl Fn(&Expression) -> bool,
    shared_reference: impl Fn(usize) -> bool,
    field_identity: impl Fn(ValueType, usize) -> Option<StructuralFieldId>,
) -> Checked<()> {
    let mut captures: Vec<_> = captures
        .iter()
        .map(|(capture, subject)| (*capture, subject))
        .collect();
    let mut lent = Vec::new();
    for (position, argument) in arguments.iter().enumerate() {
        if let ExpressionKind::Borrow { place, access, .. } = &argument.kind
            && !holds_view(place)
            && let Some((slot, path)) = place_path(id, place, &captures, &field_identity)?
        {
            lent.push(Lent {
                position,
                slot,
                path,
                mutable: *access != ReferenceAccess::Shared,
            });
        }
    }
    if lent.is_empty() {
        return Ok(());
    }
    for (position, argument) in arguments.iter().enumerate() {
        let completes_by_value =
            matches!(argument.result, Some(ValueType::Scalar(..))) || owned_record(argument);
        let active =
            if completes_by_value && !matches!(argument.kind, ExpressionKind::Borrow { .. }) {
                &lent[..lent.partition_point(|loan| loan.position < position)]
            } else {
                &lent
            };
        let touches = Touches {
            id,
            lent: active,
            shared_reference: &shared_reference,
            field_identity: &field_identity,
        };
        if let ExpressionKind::Borrow { place, .. } = &argument.kind {
            if touches.selectors(place, &mut captures)? {
                return Err(crate::reject(
                    id,
                    argument.source,
                    "loan selector that names storage another argument lends",
                ));
            }
        } else if touches.expression(argument, false, &mut captures)? {
            return Err(crate::reject(
                id,
                argument.source,
                "argument that names storage another argument lends",
            ));
        }
    }
    Ok(())
}

pub(super) type SavedSubjects<'a> = Vec<(
    arena::Handle<crate::source_state::expression::CompletedValueCapture>,
    &'a Expression,
)>;

/// A lent place: its root slot and the storage path below it. Crossing a
/// reference adds no segment: whether a path spells `Referent` depends on how
/// it was formed, and leaving it out only merges paths, never separates them.
/// A path stops at its first index or case payload, so it covers the whole
/// collection or sum: case payloads overlay one another.
pub(super) struct Lent {
    position: usize,
    slot: usize,
    path: Vec<Segment>,
    mutable: bool,
}

/// The root slot and static path a place names, without evaluating any
/// selector. `None` when the place is not rooted in a slot.
pub(super) fn place_path<'a>(
    id: MachineId,
    place: &'a Expression,
    captures: &[(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        &'a Expression,
    )],
    field_identity: &dyn Fn(ValueType, usize) -> Option<StructuralFieldId>,
) -> Checked<Option<(usize, Vec<Segment>)>> {
    let mut resolved = crate::read::storage_path::Captures::new(id, captures);
    let mut steps = Vec::new();
    let root = crate::read::storage_path::walk(
        place,
        |capture| resolved.resolve(capture),
        |projection, _| {
            match &projection.kind {
                ExpressionKind::Field { base, field } => steps.push(
                    base.result
                        .and_then(|record| field_identity(record, *field))
                        .map(Segment::Field),
                ),
                ExpressionKind::Payload { .. }
                | ExpressionKind::Index { .. }
                | ExpressionKind::ByteElement { .. } => steps.push(None),
                _ => {}
            }
            Ok(())
        },
    )?;
    let ExpressionKind::Slot(slot) = root.kind else {
        return Ok(None);
    };
    steps.reverse();
    let path = steps.into_iter().map_while(|step| step).collect();
    Ok(Some((slot, path)))
}

pub(super) struct Touches<'l> {
    id: MachineId,
    lent: &'l [Lent],
    shared_reference: &'l dyn Fn(usize) -> bool,
    field_identity: &'l dyn Fn(ValueType, usize) -> Option<StructuralFieldId>,
}

impl Touches<'_> {
    /// Whether using the storage at `slot` and `path` conflicts with a loan,
    /// by the one storage-path relation the checker also uses.
    /// `changes` marks a use that may change, move or mutably reborrow it.
    fn conflicts(&self, slot: usize, path: &[Segment], changes: bool) -> bool {
        self.lent.iter().any(|lent| {
            lent.slot == slot
                && (lent.mutable || changes)
                && terminal_semantics::storage::place_paths::may_overlap(
                    &Default::default(),
                    &lent.path,
                    path,
                )
        })
    }

    /// A saved subject's selectors are captured, so they do not evaluate
    /// again. New index operands still run while earlier argument loans
    /// are live.
    fn selectors<'a>(
        &self,
        place: &'a Expression,
        captures: &mut SavedSubjects<'a>,
    ) -> Checked<bool> {
        match &place.kind {
            ExpressionKind::Index { base, index, .. }
            | ExpressionKind::ByteElement { base, index, .. } => {
                Ok(self.selectors(base, captures)? || self.expression(index, false, captures)?)
            }
            ExpressionKind::Field { base, .. }
            | ExpressionKind::Payload { base, .. }
            | ExpressionKind::Referent(base) => self.selectors(base, captures),
            ExpressionKind::SavedSubject(_) => {
                root_slot(self.id, place, captures)?;
                Ok(false)
            }
            _ => Ok(false),
        }
    }

    /// A place touches the storage its path names; its new selectors and
    /// any root that is not a slot are evaluated expressions. A saved
    /// subject still uses its captured backing, but not its old selector.
    /// `lent_shared` marks a place a nested call borrows shared
    /// (`f(g(@items), @items)`): that loan reborrows the storage and moves
    /// no value, so it conflicts only with a mutable loan.
    fn place<'a>(
        &self,
        place: &'a Expression,
        changes: bool,
        lent_shared: bool,
        captures: &mut SavedSubjects<'a>,
    ) -> Checked<bool> {
        let mut root = place;
        loop {
            match &root.kind {
                ExpressionKind::Index { base, index, .. }
                | ExpressionKind::ByteElement { base, index, .. } => {
                    if self.expression(index, false, captures)? {
                        return Ok(true);
                    }
                    root = base;
                }
                ExpressionKind::Field { base, .. }
                | ExpressionKind::Payload { base, .. }
                | ExpressionKind::Referent(base) => root = base,
                _ => break,
            }
        }
        if !matches!(
            root.kind,
            ExpressionKind::Slot(_) | ExpressionKind::SavedSubject(_)
        ) {
            return self.expression(root, changes, captures);
        }
        let Some((slot, path)) = place_path(self.id, place, captures, self.field_identity)? else {
            return Ok(false);
        };
        // Using a whole slot moves or reborrows its value unless it is a
        // scalar copy, a shared reference or lent shared.
        let whole = !lent_shared
            && matches!(place.kind, ExpressionKind::Slot(_))
            && place.result.and_then(ValueType::scalar).is_none()
            && !(self.shared_reference)(slot);
        Ok(self.conflicts(slot, &path, changes || whole))
    }

    fn expression<'a>(
        &self,
        expression: &'a Expression,
        changes: bool,
        captures: &mut SavedSubjects<'a>,
    ) -> Checked<bool> {
        match &expression.kind {
            ExpressionKind::TheoremApplication { .. } | ExpressionKind::Applied { .. } => Ok(false),
            ExpressionKind::Atomic(operation) => {
                for operand in operation.inputs() {
                    if self.expression(operand, false, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::RegisterAccess { inputs, .. } => {
                for input in inputs {
                    if self.expression(input, false, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::DescriptorControl(operation) => {
                for (input, mutates) in operation.inputs() {
                    if self.expression(input, mutates, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::Slot(_)
            | ExpressionKind::SavedSubject(_)
            | ExpressionKind::Field { .. }
            | ExpressionKind::Payload { .. }
            | ExpressionKind::Index { .. }
            | ExpressionKind::ByteElement { .. }
            | ExpressionKind::Referent(_) => self.place(expression, changes, false, captures),
            ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::ErasedApplication(_)
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::ByteLiteral(_)
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::NativeCodeLayout { .. }
            | ExpressionKind::MachineAddress { .. }
            | ExpressionKind::Zero
            | ExpressionKind::CpuSupports(_)
            | ExpressionKind::Boolean(_) => Ok(false),
            ExpressionKind::NativeBorrow {
                operand,
                element_count,
                ..
            } => {
                let address_captures = self.expression(operand, changes, captures)?;
                let count_captures = match element_count {
                    Some(count) => self.expression(count, false, captures)?,
                    None => false,
                };
                Ok(address_captures || count_captures)
            }
            ExpressionKind::OwnedTemporary { value: operand, .. }
            | ExpressionKind::Not(operand)
            | ExpressionKind::EstablishActivationClaim {
                committed: operand, ..
            }
            | ExpressionKind::ReleaseActivationClaim { claim: operand }
            | ExpressionKind::BitwiseNot(operand)
            | ExpressionKind::IntegerBitOp { operand, .. }
            | ExpressionKind::Cast(operand)
            | ExpressionKind::Requalify(operand)
            | ExpressionKind::Establish { operand, .. }
            | ExpressionKind::RequireValueIndices { operand, .. }
            | ExpressionKind::CollectionView { base: operand, .. }
            | ExpressionKind::CollectionFixedArray { base: operand, .. }
            | ExpressionKind::StorageLocation { place: operand, .. }
            | ExpressionKind::CollectionMeasure { base: operand, .. }
            | ExpressionKind::ByteSequencePredicate { base: operand, .. }
            | ExpressionKind::IsCase {
                subject: operand, ..
            } => self.expression(operand, changes, captures),
            ExpressionKind::ByteWordLoad { base, index, .. } => Ok(self
                .expression(base, false, captures)?
                || self.expression(index, false, captures)?),
            ExpressionKind::ByteWordStore {
                base, index, value, ..
            } => Ok(self.expression(base, true, captures)?
                || self.expression(index, false, captures)?
                || self.expression(value, false, captures)?),
            ExpressionKind::Borrow {
                place,
                access,
                window: Some(crate::body::BorrowWindow::Runtime { start, end }),
                ..
            } => {
                let conflicts = if !changes && *access == ReferenceAccess::Shared {
                    self.place(place, false, true, captures)?
                } else {
                    self.expression(
                        place,
                        changes || *access != ReferenceAccess::Shared,
                        captures,
                    )?
                };
                Ok(conflicts
                    || self.expression(start, false, captures)?
                    || self.expression(end, false, captures)?)
            }
            ExpressionKind::Borrow { place, access, .. }
            | ExpressionKind::EstablishAccessReference { place, access, .. }
                if !changes && *access == ReferenceAccess::Shared =>
            {
                self.place(place, false, true, captures)
            }
            ExpressionKind::Borrow { place, access, .. }
            | ExpressionKind::EstablishAccessReference { place, access, .. } => self.expression(
                place,
                changes || *access != ReferenceAccess::Shared,
                captures,
            ),
            ExpressionKind::CpuHint {
                operands: elements, ..
            }
            | ExpressionKind::PackedInteger {
                operands: elements, ..
            }
            | ExpressionKind::Array { elements } => {
                for element in elements {
                    if self.expression(element, changes, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::CollectionSubslice {
                base, start, end, ..
            } => {
                if self.expression(base, changes, captures)? {
                    return Ok(true);
                }
                for operand in start.iter().chain(end.iter()) {
                    if self.expression(operand, false, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
                for (_, operand) in fields {
                    if self.expression(operand, changes, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::Block { .. } => Ok(!self.lent.is_empty()),
            ExpressionKind::Match {
                subjects,
                arms,
                default,
            } => {
                for operand in subjects {
                    if self.expression(&operand.value, changes, captures)? {
                        return Ok(true);
                    }
                }
                let outer = captures.len();
                captures.extend(
                    subjects
                        .iter()
                        .map(|operand| (operand.capture, &operand.value)),
                );
                let result = (|| {
                    for (selector, arm) in arms {
                        if let Some(pattern) = selector.test()
                            && self.expression(pattern, false, captures)?
                        {
                            return Ok(true);
                        }
                        if self.expression(arm, changes, captures)? {
                            return Ok(true);
                        }
                    }
                    match default {
                        Some(arm) => self.expression(arm, changes, captures),
                        None => Ok(false),
                    }
                })();
                captures.truncate(outer);
                result
            }
            ExpressionKind::TestMembership {
                subject: left,
                predicate: right,
                ..
            }
            | ExpressionKind::Strict { left, right, .. }
            | ExpressionKind::ShortCircuit { left, right, .. } => Ok(self
                .expression(left, false, captures)?
                || self.expression(right, false, captures)?),
            ExpressionKind::Call {
                callee, arguments, ..
            } => {
                if let Some(operand) = callee.operand()
                    && self.expression(operand, false, captures)?
                {
                    return Ok(true);
                }
                for argument in arguments {
                    if self.expression(argument, false, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }
}
