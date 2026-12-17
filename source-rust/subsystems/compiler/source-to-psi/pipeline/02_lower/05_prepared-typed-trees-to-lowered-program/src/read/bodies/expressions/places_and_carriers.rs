//! Place observation, referenced places, and membership-carrier validation.

use semantic_vocabulary::MachineId;
use terminal_check_tables::Checked;

use super::foreign;
use crate::body::{Expression, ExpressionKind, ValueType};
use crate::read::authority::Access;
use crate::read::{Program, Slot};
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::{SourceOrigin, reject};

impl<'t> Program<'t> {
    pub(in crate::read) fn referenced_place(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        operand: ExpressionHandle,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let descriptor = if let ExpressionNode::Name(path) = self.node(id, operand)?
            && let Ok(slot) = self.slot_of(id, slots, path)
            && !slots[slot].erased
        {
            let value = Expression {
                source,
                call_context: None,
                kind: ExpressionKind::Slot(slot),
                result: Some(slots[slot].value_type),
            };
            // Incoming borrowed formals already address their referent.
            if slots[slot].borrowed.is_some() {
                return Ok(Some(value));
            }
            value
        } else {
            self.place(id, slots, operand, None, Access::Replace)?
        };
        if let Some(held) = descriptor.result
            && let Some((referent, _)) = self.reference_referent(id, held)?
        {
            return Ok(Some(Expression {
                source,
                call_context: None,
                kind: ExpressionKind::Referent(Box::new(descriptor)),
                result: Some(referent),
            }));
        }
        Ok(None)
    }

    /// A named place where a value is expected. A place that holds a
    /// reference of another access than the reference expected lends its
    /// referent on with the expected access: an exclusive reference stored
    /// into a shared field is a shared reborrow through it, which freezes
    /// it (loans.md, "Reborrow lineage and access"), and the reverse asks a
    /// shared reference for access it does not hold and is rejected there.
    /// Every other place is seen as `observed` says.
    pub(super) fn held(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        value: Expression,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let value = self.retain_view_input(id, slots, value, expected)?;
        if let (Some(wanted @ ValueType::Record(wanted_row, _, _)), Some(carried)) =
            (expected, value.result)
            && let ValueType::Record(carried_row, _, _) = carried
            && wanted_row != carried_row
            && self.reference_referent(id, wanted)?.is_some()
            && self.reference_referent(id, carried)?.is_some()
        {
            return self.borrow_value(id, slots, handle, wanted, source);
        }
        self.observed(id, value, expected)
    }

    /// The implicit route reads only two identical, unqualified enum types.
    /// Payloads require the selected Equatable call; domains.md, "Operands"
    /// requires a declared operator or explicit cast for qualified values.
    pub(in crate::read) fn intrinsic_enum_equality(
        &self,
        id: MachineId,
        left: Option<ValueType>,
        right: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<bool> {
        let Some(left_record) = self.opened(id, left, Access::Read)? else {
            return Ok(false);
        };
        let Some(right_record) = self.opened(id, right, Access::Read)? else {
            return Ok(false);
        };
        if [left, right]
            .into_iter()
            .flatten()
            .any(|value| !value.qualification().is_none())
        {
            return Err(reject(
                id,
                source,
                "builtin equality requires unqualified operands",
            ));
        }
        if left != right {
            return Err(reject(id, source, "equality operand types differ"));
        }
        let _ = right_record;
        self.require_intrinsic_tag_equality(id, left_record)?;
        Ok(true)
    }

    /// A place that holds a reference, as the context that names it sees it.
    /// A reference context transports the permission descriptor; an ordinary
    /// value context observes its exact referent, so the path crosses the
    /// descriptor there (structural_access.md: "the explicit `Referent` path
    /// segment crosses the borrowed boundary"). The rule is the place's
    /// type's, not the place's kind's: a local that holds a reference and a
    /// record field that holds one (`carrier.cell.value`) cross alike.
    pub(in crate::read) fn observed(
        &mut self,
        id: MachineId,
        value: Expression,
        expected: Option<ValueType>,
    ) -> Checked<Expression> {
        let Some(held @ ValueType::Record(..)) = value.result else {
            return Ok(value);
        };
        if let Some(expected) = expected
            && self.reference_referent(id, expected)?.is_some()
        {
            return Ok(value);
        }
        let Some((referent, _)) = self.reference_referent(id, held)? else {
            return Ok(value);
        };
        // Crossing a reference to reach a record is a place projection.
        // Crossing one to read its scalar whole where a value type receives
        // it is a dereference, which the source must write.
        if let ValueType::Scalar(scalar, _) = referent
            && expected.is_some()
        {
            return Err(crate::read::rejections::implicit_dereference(
                id,
                value.source,
                scalar,
            ));
        }
        Ok(Expression {
            call_context: None,
            source: value.source,
            kind: ExpressionKind::Referent(Box::new(value)),
            result: Some(referent),
        })
    }

    pub(in crate::read) fn produces_borrow_temporary(node: &ExpressionNode) -> bool {
        matches!(
            node,
            ExpressionNode::Boolean(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::ZeroValue(_)
        )
    }

    /// Read a place for the access its caller needs. Each receiver of a
    /// projected write is opened for writing and crosses any reference it
    /// holds. The final destination of a replacement keeps its own type so
    /// assigning to a reference field replaces the descriptor.
    pub(in crate::read) fn place(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: ExpressionHandle,
        expected: Option<ValueType>,
        access: Access,
    ) -> Checked<Expression> {
        if access == Access::Read {
            return match self.node(id, target)? {
                ExpressionNode::Member(member) => {
                    let source = SourceOrigin::of(self.typed.expression_table.source_span(target));
                    let value = self.member(id, slots, target, member, source, Access::Read)?;
                    let value = if value
                        .result
                        .is_some_and(|ty| self.accessor_leaf_info(ty).is_some())
                    {
                        self.maybe_read_access_leaf(id, value)?
                    } else {
                        value
                    };
                    self.held(id, slots, target, value, expected, source)
                }
                ExpressionNode::Indexed(indexed) => {
                    if let Some(view) = self.borrowed_array_range(
                        id,
                        slots,
                        target,
                        expected,
                        SourceOrigin::of(self.typed.expression_table.source_span(target)),
                        None,
                    )? {
                        return Ok(view);
                    }
                    let value = self.indexed(
                        id,
                        slots,
                        indexed,
                        target,
                        expected,
                        Access::Read,
                        crate::read::arrays::ElementRead::Whole,
                    )?;
                    self.complete_formed_operator(id, target, &value)?;
                    if value
                        .result
                        .is_some_and(|ty| self.accessor_leaf_info(ty).is_some())
                    {
                        self.maybe_read_access_leaf(id, value)
                    } else {
                        Ok(value)
                    }
                }
                _ => self.expression(id, slots, target, expected),
            };
        }
        let resolved = self.constant_value(id, target)?;
        let constant = resolved != target;
        if constant && access != Access::Borrow {
            let source = SourceOrigin::of(self.typed.expression_table.source_span(target));
            return Err(reject(id, source, "a constant has no writable storage"));
        }
        let node = self.typed.expression_table.expression(resolved);
        if access == Access::Borrow && (constant || Self::produces_borrow_temporary(node)) {
            // Each occurrence owns its evaluated value for the lifetime of the loan,
            // except non-constant expressions that already yield a borrowed view or a
            // reference whose referent is expected.
            let source = SourceOrigin::of(self.typed.expression_table.source_span(target));
            let value = self.expression(id, slots, target, expected)?;
            let already_borrowed = !constant
                && match value.result {
                    Some(actual) => {
                        self.is_borrowed_view(actual)
                            || (self.reference_referent(id, actual)?.is_some()
                                && !expected.is_some_and(|want| self.same_type(Some(actual), want)))
                    }
                    None => false,
                };
            if already_borrowed {
                return Ok(value);
            }
            let scalar_home = value
                .result
                .and_then(ValueType::scalar)
                .map(|scalar| {
                    if Self::has_builtin_scalar_storage(scalar) {
                        self.plain_scalar_storage(id, scalar)
                    } else {
                        let constructed = self
                            .typed
                            .expression_table
                            .constructed_value_type_reference(target);
                        let reference = self
                            .typed
                            .type_reference_table
                            .contains_type_reference(constructed)
                            .then_some(constructed);
                        self.scalar_storage_for_reference(id, scalar, reference)
                    }
                })
                .transpose()?;
            return Ok(Expression {
                call_context: None,
                result: value.result,
                source,
                kind: ExpressionKind::OwnedTemporary {
                    occurrence: target.into(),
                    value: Box::new(value),
                    scalar_home,
                },
            });
        }
        let projection = if access == Access::Replace {
            Access::Write
        } else {
            access
        };
        let value = match node {
            ExpressionNode::Member(member) => {
                let source = SourceOrigin::of(self.typed.expression_table.source_span(target));
                self.member(id, slots, target, member, source, projection)?
            }
            ExpressionNode::Indexed(indexed) => {
                if access == Access::Borrow
                    && let Some(view) = self.borrowed_array_range(
                        id,
                        slots,
                        target,
                        expected,
                        SourceOrigin::of(self.typed.expression_table.source_span(target)),
                        None,
                    )?
                {
                    return Ok(view);
                }
                self.indexed(
                    id,
                    slots,
                    indexed,
                    target,
                    expected,
                    projection,
                    crate::read::arrays::ElementRead::Whole,
                )?
            }
            _ => return self.expression(id, slots, target, expected),
        };
        self.complete_formed_operator(id, target, &value)?;
        if access == Access::Replace {
            return Ok(value);
        }
        self.observed(id, value, expected)
    }
}

impl Program<'_> {
    /// An operator operand is a value: `expressions.md`, "Explicit
    /// dereference", lists operator operands among the places where Omega
    /// never inserts a dereference, so `v + 1u8` with `v: @u8` is wrong and
    /// `$v + 1u8` is right. The operand was read without a receiving type,
    /// so the reader recognizes the two implicit routes here: a borrowed
    /// formal named whole, and a held reference crossed to its scalar.
    pub(in crate::read) fn require_explicit_operand(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        value: &Expression,
    ) -> Checked<()> {
        let Some(ValueType::Scalar(scalar, _)) = value.result else {
            return Ok(());
        };
        let crossed = matches!(value.kind, ExpressionKind::Referent(_));
        let implicit = match self.node(id, handle)? {
            ExpressionNode::Name(path) => {
                crossed
                    || self
                        .slot_of(id, slots, path)
                        .is_ok_and(|slot| slots[slot].borrowed.is_some())
            }
            ExpressionNode::Member(_) => crossed,
            _ => false,
        };
        if implicit {
            return Err(crate::read::rejections::implicit_dereference(
                id,
                value.source,
                scalar,
            ));
        }
        Ok(())
    }

    /// Form the predicate on its declared carrier. Routed membership also
    /// needs evidence for this completed operand at the test's execution point.
    pub(in crate::read) fn require_membership_carrier(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        test: crate::source_state::expression::ExecutableDomainTest,
    ) -> Checked<Option<(Expression, crate::body::DomainInstance)>> {
        let definition = if test.application.is_valid() {
            Some(self.domain_theory(
                id,
                crate::body::DomainInstance {
                    declaration: test.domain,
                    identity: test.application,
                },
            )?)
        } else {
            self.typed.domain_definition(test.domain)
        };
        let Some(definition) = definition else {
            return Err(foreign(
                id,
                "membership in a domain without its declaration",
            ));
        };
        let retain_domain = definition.requires_result_membership();
        // A checked unrestricted plan can leave an ordinary Boolean predicate.
        // Keep independent access and content evidence when the plan needs it.
        let needs_evidence = !matches!(
            definition.issuance(),
            crate::source_state::domain::DomainIssuance::Unrestricted
        ) || definition.requires_access_retention()
            || !definition.content_projections.is_empty();
        if !self.typed.domain_type_parameters(definition).is_empty()
            || !definition.index_arguments.is_empty()
        {
            if needs_evidence {
                return Err(foreign(id, "routed membership without its applied domain"));
            }
            return Ok(None);
        }
        let target_type = definition.target_type;
        let carrier = self.value_type(id, target_type)?;
        let landing = self
            .wholly_anonymous(test.subject)
            .then_some(carrier.erased());
        let subject = self.expression(id, slots, test.subject, landing)?;
        self.checked_membership_carrier(id, definition, carrier, subject.result, subject.source)?;
        let domain = crate::body::DomainInstance {
            declaration: test.domain,
            identity: if test.application.is_valid() {
                test.application
            } else {
                definition.semantic_id
            },
        };
        if retain_domain || test.application.is_valid() {
            let actual = subject
                .result
                .ok_or_else(|| reject(id, subject.source, "domain membership without a value"))?;
            self.form_domain(
                id,
                domain,
                actual,
                subject.source,
                crate::read::types::DomainUse::test(needs_evidence),
            )?;
        }
        Ok(needs_evidence.then_some((subject, domain)))
    }

    pub(in crate::read) fn checked_membership_carrier(
        &mut self,
        id: MachineId,
        definition: &crate::source_state::domain::DomainDefinition,
        carrier: ValueType,
        actual: Option<ValueType>,
        at: SourceOrigin,
    ) -> Checked<()> {
        if let (Some(ValueType::Scalar(found, _)), ValueType::Scalar(wanted, _)) = (actual, carrier)
            && found != wanted
        {
            return Err(crate::read::rejections::membership_carrier(
                id, at, found, wanted,
            ));
        }
        let typed = self.typed;
        let mismatch = || {
            let kind = if definition.alias.is_some() {
                "domain alias"
            } else {
                "domain"
            };
            reject(
                id,
                at,
                format!(
                    "membership in {kind} `{}` requires carrier `{}`",
                    definition.name,
                    typed.display_type_reference(definition.target_type)
                ),
            )
        };
        let actual = actual.ok_or_else(mismatch)?;
        let plain = carrier.erased().qualified(crate::body::Qualification::NONE);
        let exact =
            plain.is_some() && actual.erased().qualified(crate::body::Qualification::NONE) == plain;
        if !exact && !self.represented_domain_carrier(id, actual, carrier, definition)? {
            return Err(mismatch());
        }
        let supplied = actual.qualification();
        let required = carrier.qualification();
        if let Some(missing) = required
            .domains
            .members()
            .find(|member| !supplied.domains.contains(*member))
        {
            return Err(reject(
                id,
                at,
                format!(
                    "the carrier of domain `{}` requires membership in {}",
                    definition.name,
                    self.domain_named(missing),
                ),
            ));
        }
        if let Some(policy) = required.policy
            && supplied.policy != Some(policy)
        {
            return Err(reject(
                id,
                at,
                format!(
                    "the carrier of domain `{}` requires the `{}` arithmetic policy",
                    definition.name,
                    crate::body::Policy::domain(Some(policy)).name(),
                ),
            ));
        }
        Ok(())
    }
}
