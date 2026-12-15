use crate::publication::identity as foreign;
use crate::read::refuse_at;
/*
The statement family of the reader: local bindings, locals declared without
an initializer, and assignment. An assignment to a name rebinds its slot (a
scalar value, or the fresh root of a whole record value); an assignment to a
member path is a store into that exact field of a mutable local's record; an
assignment to a scalar local declared without an initializer is a store into
its home. A `mutable` formal that holds its own value is assigned and stored
into as a `mutable` local is; any other formal that holds its own value is
immutable. A formal passed by `@mutable` is stored into in place: a scalar
referent like a home, a field of a record referent like a field of a mutable
local.
*/

use crate::source_state::expression::{ExpressionHandle, ExpressionNode, UnaryOperator};
use crate::source_state::statement::{
    StatementHandle, StatementNode, TableAssignment, TableLocalData,
};
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::StructuralAccess;

use crate::body::{ExpressionKind, Statement, ValueType};
use crate::read::authority::Access;
use crate::read::references::reference_access_violation;
use crate::read::{Program, Slot};
use crate::{SourceOrigin, Unserved, reject};

impl Program<'_> {
    pub(in crate::read) fn evaluated_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        expression: ExpressionHandle,
        discards_result: bool,
    ) -> Checked<Statement> {
        let mut expression = self.expression(id, slots, expression, None)?;
        crate::lower::operational::boundary(&mut expression);
        Ok(Statement::Evaluate {
            expression,
            discards_result,
        })
    }

    /// Open computed const arguments inside a local's type annotation (for
    /// example `LayoutStorage<Payload, Policy<(Value + 1u64)>>`) still carry
    /// exact-arithmetic obligations under the enclosing machine's `requires`,
    /// even when the policy's `plan` does not depend on that parameter.
    pub(in crate::read) fn type_const_argument_checks(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        local: &TableLocalData,
    ) -> Checked<Vec<Statement>> {
        use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
        if self.mathematical
            || local.relevance != language_core::BindingRelevance::Relevant
            || !local.type_reference.is_valid()
            || local.type_is_inferred
            || self.names_indexed_data(local.type_reference)
        {
            return Ok(Vec::new());
        }
        let types = &self.typed.type_reference_table;
        let mut root = local.type_reference;
        loop {
            if !types.contains_type_reference(root) {
                return Ok(Vec::new());
            }
            match types.type_reference(root) {
                TypeReferenceNode::Reference { referee, .. } => root = *referee,
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => root = *element_type,
                TypeReferenceNode::Constrained { base_type, .. } => root = *base_type,
                TypeReferenceNode::Generic { .. } => break,
                TypeReferenceNode::ConstExpression(expr) => {
                    if !crate::source_state::domain::index_argument_is_closed(self.typed, root)
                        && self.typed.expression_table.expression_is_valid(*expr)
                        && !matches!(
                            self.typed.expression_table.expression(*expr),
                            ExpressionNode::Integer(_)
                                | ExpressionNode::Boolean(_)
                                | ExpressionNode::Name(_)
                        )
                    {
                        return Ok(vec![self.evaluated_expression(id, slots, *expr, true)?]);
                    }
                    return Ok(Vec::new());
                }
                _ => return Ok(Vec::new()),
            }
        }
        let mut expressions = Vec::new();
        let mut work: Vec<TypeReferenceHandle> = match types.type_reference(root) {
            TypeReferenceNode::Generic { arguments, .. } => {
                let handles = types.type_reference_handles(*arguments);
                if handles.is_empty() {
                    return Ok(Vec::new());
                }
                handles.iter().rev().copied().collect()
            }
            _ => unreachable!("peel loop only breaks on Generic"),
        };
        while let Some(current) = work.pop() {
            if !types.contains_type_reference(current) {
                continue;
            }
            match types.type_reference(current) {
                TypeReferenceNode::Generic { arguments, .. } => {
                    let handles = types.type_reference_handles(*arguments);
                    for &arg in handles.iter().rev() {
                        work.push(arg);
                    }
                }
                TypeReferenceNode::Reference { referee, .. } => work.push(*referee),
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => work.push(*element_type),
                TypeReferenceNode::Constrained { base_type, .. } => work.push(*base_type),
                TypeReferenceNode::ConstExpression(expr)
                    if !crate::source_state::domain::index_argument_is_closed(
                        self.typed, current,
                    ) && self.typed.expression_table.expression_is_valid(*expr)
                        && !matches!(
                            self.typed.expression_table.expression(*expr),
                            ExpressionNode::Integer(_)
                                | ExpressionNode::Boolean(_)
                                | ExpressionNode::Name(_)
                        ) =>
                {
                    expressions.push(*expr);
                }
                _ => {}
            }
        }
        if expressions.is_empty() {
            return Ok(Vec::new());
        }
        let mut checks = Vec::with_capacity(expressions.len());
        for expr in expressions {
            checks.push(self.evaluated_expression(id, slots, expr, true)?);
        }
        Ok(checks)
    }

    pub(in crate::read) fn call_statement_at(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: StatementHandle,
    ) -> Checked<crate::body::Expression> {
        let StatementNode::Call(call) = self.typed.statement_table.statement(handle) else {
            return Err(foreign(
                id,
                "call occurrence does not name a call statement",
            ));
        };
        if call.runtime_call.is_none() {
            self.bound_target(id, call.target_symbol)?;
        }
        let source = self.authored_node(
            id,
            crate::source_state::SourceNode::Statement(handle),
            call.source_span,
        )?;
        let mut called = self.call_statement(id, slots, call, source)?;
        self.cite_theorem(&mut called);
        Ok(called)
    }

    /// A machine that runs cites a theorem over indexed data by calling it.
    /// The theorem does no work, so the call is a fact-only invocation and
    /// emits no call: contracts.md, "Citation and induction": "Establish its
    /// `requires` under exact operand substitution before importing its
    /// `ensures`; erase the call if fact-only." The call becomes a theorem
    /// application that names the theorem's machine. A mathematical body
    /// is read as a proof instead, where a citation is the theorem itself.
    fn cite_theorem(&self, called: &mut crate::body::Expression) {
        use crate::body::{CallTarget, ExpressionKind};
        if self.mathematical {
            return;
        }
        let ExpressionKind::Call {
            callee: CallTarget::Machine(callee),
            required_contract: None,
            static_reach_binding: None,
            forwarded_binders,
            static_reach_arguments,
            proof_arguments,
            arguments,
            designated: None,
        } = &mut called.kind
        else {
            return;
        };
        if !forwarded_binders.is_empty()
            || !static_reach_arguments.is_empty()
            || !proof_arguments.is_empty()
        {
            return;
        }
        let theorem = self
            .symbols
            .get(*callee)
            .and_then(|symbol| self.typed.machine_by_own_or_state_symbol(*symbol))
            .is_some_and(|machine| self.is_family_theorem(machine));
        if theorem {
            called.kind = ExpressionKind::TheoremApplication {
                source: terminal_psi::TheoremSource::Named(*callee),
                arguments: std::mem::take(arguments),
                fields: Vec::new(),
                sums: Vec::new(),
                instantiation: Vec::new(),
            };
        }
    }

    /// A slice formal carries a descriptor for borrowed backing. A whole
    /// assignment needs a stored value to replace. Indexed stores and
    /// assignment to an owned descriptor local have their own destinations.
    fn require_whole_replacement(
        &self,
        id: MachineId,
        slots: &[Slot],
        index: usize,
        source: SourceOrigin,
    ) -> Checked<()> {
        if slots[index].borrowed.is_some()
            && !slots[index].homed
            && !self
                .signatures
                .get(id)
                .and_then(|signature| signature.borrowed(index))
                .is_some_and(|borrowed| borrowed.referent == crate::body::BorrowedReferent::Value)
        {
            return Err(reject(id, source, "whole assignment through a reference"));
        }
        Ok(())
    }

    pub(in crate::read) fn assignment(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        assignment: &TableAssignment,
    ) -> Checked<Statement> {
        let assigned = |program: &Self, value: &crate::Expression, place: ValueType| {
            program.mistyped(
                id,
                value.source,
                crate::read::rejections::Destination::Assigned,
                Some(place),
                value.result,
                "assigned value type",
            )
        };
        let source = SourceOrigin::of(self.typed.expression_table.source_span(assignment.target));
        // Only a store or the synthetic write paired with an observed update
        // names the atomic cell as its assignment target. An exchange outcome
        // assigned to an existing local follows the ordinary replacement path.
        if let ExpressionNode::Atomic(atomic) = self.node(id, assignment.value)?
            && (matches!(
                atomic.ordering,
                language_core::atomic::AtomicOrderingPlan::Store(_)
            ) || atomic.result.is_valid())
        {
            return self.atomic_store(id, slots, assignment.target, atomic, source);
        }
        let write_refusal = |slot: &Slot, reason| {
            // A borrowed formal's slot names its referent directly, so the
            // path has no explicit descriptor crossing to check its access.
            match (slot.erased, slot.borrowed) {
                (false, Some(language_core::ReferenceAccess::Shared)) => {
                    reference_access_violation(
                        id,
                        source,
                        StructuralAccess::MutableBorrow,
                        StructuralAccess::SharedBorrow,
                    )
                }
                (false, None) => reject(
                    id,
                    source,
                    "writing to an immutable owned binding requires `mutable`",
                ),
                _ => reject(id, source, reason),
            }
        };
        match self.node(id, assignment.target)? {
            ExpressionNode::Name(path) => {
                let slot = self.slot_of(id, slots, path)?;
                if slots[slot].borrowed.is_some() {
                    return Err(reject(
                        id,
                        source,
                        "this reference binding is immutable. A store through a writable reference uses `$`",
                    ));
                }
                if !slots[slot].assignable {
                    return Err(write_refusal(
                        &slots[slot],
                        "assignment to an immutable binding",
                    ));
                }
                let value_type = slots[slot].value_type;
                // Evaluate the RHS with a fresh covariant variable so it
                // cannot pin a mutable local's elided view lifetime to one input.
                let rhs_expected = self.match_arm_expected(id, value_type, false);
                let mut value =
                    self.initializer(id, slots, assignment.value, Some(rhs_expected), true)?;
                if !value.diverges() && !self.assigns_to_mutable_local(id, value.result, value_type)
                {
                    match self.transport_record_expression(id, value, value_type) {
                        Ok(transported) => value = transported,
                        Err(original) => return Err(assigned(self, &original, value_type)),
                    }
                }
                let value = if !value.diverges()
                    && let ValueType::Record(record, _, _) = value_type
                {
                    let indices = self.record_value_indices(id, record)?;
                    if indices.is_empty() {
                        value
                    } else {
                        let result = value.result;
                        let value_source = value.source;
                        crate::Expression {
                            call_context: None,
                            kind: ExpressionKind::RequireValueIndices {
                                operand: Box::new(value),
                                indices: indices
                                    .into_iter()
                                    .map(|(_, field, _)| {
                                        (
                                            field,
                                            crate::body::ValueIndexExpectation::SameAsSlot(slot),
                                        )
                                    })
                                    .collect(),
                            },
                            result,
                            source: value_source,
                        }
                    }
                } else {
                    value
                };
                self.authorized(id, value_type, Access::Replace)?;
                // Record locals and homed scalars name storage that loans
                // may still observe. Replace there
                // through the same captured-place store as a field
                // (structural_access.md: "Root, field, and indexed
                // destinations do not change construction semantics"), so
                // the checker sees the write.
                let stored = slots[slot].homed || matches!(value_type, ValueType::Record(..));
                // An outer scalar written by an arm, or a mutable scalar local
                // governed by an access policy, needs a storage home so writes
                // pass through checked storage operations.
                let mut governed_scalar = false;
                if !stored {
                    for domain in value_type.qualification().domains.members() {
                        if self.domain_theory(id, domain)?.requires_access_retention() {
                            governed_scalar = true;
                            break;
                        }
                    }
                }
                let slot_home = if !stored
                    && (self.block_floor.is_some_and(|floor| slot < floor) || governed_scalar)
                {
                    let owner =
                        *terminal_check_tables::row(&self.symbols, id, id, Construct::Machine)?;
                    let (_, state) = self.declaration(id, owner)?;
                    let declared = self
                        .typed
                        .declared_binding_type_by_symbol(state, slots[slot].symbol);
                    let storage = match (declared, value_type) {
                        (_, ValueType::Scalar(scalar, qualification))
                            if qualification.policy.is_none()
                                && Self::has_builtin_scalar_storage(scalar) =>
                        {
                            self.plain_scalar_storage(id, scalar)?
                        }
                        (Some(reference), _) => self.storage_type(id, reference, value_type)?,
                        _ => return Err(foreign(id, "assigned value type")),
                    };
                    Some(self.data_type(id, storage)?.identity.clone())
                } else {
                    None
                };
                Ok(if stored || slot_home.is_some() {
                    Statement::Store {
                        slot_home,
                        destination: crate::Expression {
                            call_context: None,
                            kind: ExpressionKind::Slot(slot),
                            result: Some(value_type),
                            source,
                        },
                        value,
                        source,
                    }
                } else {
                    Statement::Bind { slot, value }
                })
            }
            ExpressionNode::Member(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Unary(crate::source_state::expression::TableUnaryExpression {
                operator: crate::source_state::expression::UnaryOperator::Dereference,
                ..
            }) => {
                // A destination names existing local storage. Retain its
                // expression intact after checking the root's authority;
                // lowering captures its selectors before the replacement.
                //
                // A field that holds a reference is the descriptor's place:
                // assigning to it replaces the reference, where naming it as
                // a value would observe its referent (`expressions::observed`).
                // lifetimes.md, "Carried-loan transport": "Assignment
                // evaluates the replacement while old loans remain active,
                // ends the overwritten field's carried loans, then installs
                // the replacement's exact loans."
                let place = self.place(id, slots, assignment.target, None, Access::Replace)?;
                if let ExpressionKind::Slot(slot) = place.kind {
                    self.require_whole_replacement(id, slots, slot, source)?;
                }
                let Some(stored) = place.result else {
                    return Err(reject(id, source, "assigned value type"));
                };
                if let Some(accessor) = self.accessor_leaf_info(stored).cloned() {
                    self.require_mutable_access_view_place(
                        id,
                        slots,
                        &place,
                        language_core::ReferenceAccess::WriteOnly,
                        source,
                    )?;
                    let value_expected = accessor.value;
                    let value =
                        self.expression(id, slots, assignment.value, Some(value_expected))?;
                    if !value.diverges() && !self.agrees(value.result, Some(value_expected)) {
                        return Err(assigned(self, &value, value_expected));
                    }
                    let call =
                        self.make_accessor_write_call(id, place, value, &accessor, source)?;
                    return Ok(Statement::Evaluate {
                        expression: call,
                        discards_result: false,
                    });
                }
                // A byte assignment writes through the view, not over its
                // descriptor. Keep the read expression out of the place walk.
                let storage = if let ExpressionKind::ByteElement { base, .. } = &place.kind {
                    let Some(value_type @ ValueType::Record(record, _, _)) = base.result else {
                        return Err(foreign(id, "assigned value type"));
                    };
                    use crate::StorageShape::ByteSequence;
                    use terminal_psi::{ByteSequenceCarrier::BorrowedView, StructuralAccess};

                    let writable = match self.data_type(id, record)?.shape {
                        ByteSequence(BorrowedView {
                            access: Some(StructuralAccess::MutableBorrow),
                        }) => true,
                        // An incoming direct view draws permission from its formal.
                        ByteSequence(BorrowedView { access: None }) => matches!(
                            base.kind,
                            ExpressionKind::Slot(slot)
                                if slots[slot].borrowed == Some(language_core::ReferenceAccess::Mutable)
                        ),
                        _ => false,
                    };
                    if !writable {
                        // A view known to be shared is a verdict: its carrier
                        // says so, or it is a shared formal or the working
                        // binding of one, which shares the formal's symbol.
                        let shared = match self.data_type(id, record)?.shape {
                            ByteSequence(BorrowedView {
                                access: Some(StructuralAccess::SharedBorrow),
                            }) => true,
                            ByteSequence(BorrowedView { access: None }) => matches!(
                                base.kind,
                                ExpressionKind::Slot(slot) if slots.iter().any(|formal| {
                                    formal.symbol == slots[slot].symbol
                                        && formal.borrowed
                                            == Some(language_core::ReferenceAccess::Shared)
                                })
                            ),
                            _ => false,
                        };
                        if shared {
                            return Err(reference_access_violation(
                                id,
                                source,
                                StructuralAccess::MutableBorrow,
                                StructuralAccess::SharedBorrow,
                            ));
                        }
                        return Err(reject(
                            id,
                            source,
                            "store through a byte view without mutable access",
                        ));
                    }
                    self.authorized(id, value_type, Access::Write)?;
                    base.as_ref()
                } else {
                    &place
                };
                let byte_store = matches!(place.kind, ExpressionKind::ByteElement { .. });
                let root = crate::read::storage_path::walk(
                    storage,
                    |_| Err(reject(id, source, "store into a value that is not a local")),
                    // The captured path retains a payload's exact case and
                    // field. Storage checking proves that case at the store;
                    // ancestry itself grants no membership or write authority.
                    |_, _| Ok(()),
                )?;
                let ExpressionKind::Slot(slot) = root.kind else {
                    return Err(reject(id, source, "store into a value that is not a local"));
                };
                let crossed = self.reference_place_access(
                    id,
                    slots,
                    storage,
                    language_core::ReferenceAccess::WriteOnly,
                )?;
                if !crossed && !byte_store && !slots[slot].assignable {
                    return Err(write_refusal(
                        &slots[slot],
                        "store into an immutable binding",
                    ));
                }
                if byte_store
                    && slots[slot].borrowed == Some(language_core::ReferenceAccess::Shared)
                {
                    return Err(reject(
                        id,
                        source,
                        "store through shared descriptor storage",
                    ));
                }
                self.written_through(id, storage)?;
                let value = self.initializer(id, slots, assignment.value, Some(stored), true)?;
                if !value.diverges() && !self.agrees(value.result, Some(stored)) {
                    return Err(assigned(self, &value, stored));
                }
                self.authorized(id, stored, Access::Replace)?;
                Ok(Statement::Store {
                    slot_home: None,
                    destination: place,
                    value,
                    source,
                })
            }
            ExpressionNode::MachineValue(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::ZeroValue(_) => {
                Err(reject(id, source, "assignment to a projected place"))
            }
        }
    }

    pub(in crate::read) fn local(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        local: &TableLocalData,
    ) -> Checked<(Slot, Statement)> {
        let unserved = |what| Err(refuse_at(id, Unserved::Statement(what)));
        let fault = |what| Err(foreign(id, what));
        match local.role {
            language_core::LocalBindingRole::Value
            | language_core::LocalBindingRole::DispatchSubject => {}
            language_core::LocalBindingRole::AssemblyRegister => {
                if local.initial_value.is_valid() || !local.is_mutable {
                    return fault("assembly register with an implicit initial value");
                }
                return Ok((
                    Slot {
                        symbol: local.symbol,
                        value_type: self.local_type(id, local.type_reference)?,
                        assignable: true,
                        homed: false,
                        erased: false,
                        borrowed: None,
                        borrowed_regions: crate::body::Regions::NONE,
                    },
                    Statement::AssemblyRegister {
                        slot: self.next_slot(slots),
                    },
                ));
            }
            language_core::LocalBindingRole::AtomicObservedResult => {
                return fault("atomic observed result");
            }
            // A pattern's marker binds no value: the body driver reads it
            // with `record_pattern` and never as a local.
            language_core::LocalBindingRole::RecordPattern => {
                return fault("record pattern binding");
            }
            language_core::LocalBindingRole::ArmPattern => return fault("arm pattern binding"),
            language_core::LocalBindingRole::DispatchObservation => {
                return fault("dispatch observation");
            }
        }
        if !local.symbol.is_valid() {
            return fault("local without a symbol");
        }
        if local.reflected_query_origin.is_some() {
            return fault("reflected query");
        }
        // A selector must keep the value captured before later operands run.
        // Resolution emits an immutable relevant binding. The ordinary
        // binder below evaluates it once and keeps its complete carrier,
        // including any supported backing.
        if local.is_operand_capture {
            if local.role != language_core::LocalBindingRole::Value
                || local.is_mutable
                || local.relevance != language_core::BindingRelevance::Relevant
            {
                return fault("operand capture without its immutable value binding");
            }
            if !self
                .typed
                .expression_table
                .expression_is_valid(local.initial_value)
                || !self
                    .typed
                    .type_reference_table
                    .contains_type_reference(local.type_reference)
            {
                return fault("operand capture without its retained initializer and type");
            }
        }
        // Dispatch subjects and saved operands may retain an incoming
        // reference. Capture its storage binding, never the referent value.
        if (local.is_operand_capture
            || local.role == language_core::LocalBindingRole::DispatchSubject)
            && local.type_reference.is_valid()
            && let crate::source_state::types::TypeReferenceNode::Reference {
                referee, access, ..
            } = self
                .typed
                .type_reference_table
                .type_reference(local.type_reference)
            && self.view_type(id, local.type_reference)?.is_none()
        {
            if local.is_mutable || local.relevance != language_core::BindingRelevance::Relevant {
                return fault("reference capture without an immutable relevant binding");
            }
            // An inferred field type still names the record declaration's
            // lifetime parameters. The place supplies their actual arguments.
            // Check the carrier and domains here and keep the place's complete
            // type on the slot. Authored types also constrain the regions.
            let declared = self.local_type(id, *referee)?;
            let matches_referent = |program: &mut Self, actual: ValueType| {
                if local.type_is_inferred {
                    actual.erased() == declared.erased()
                        && program.region_tuple(actual.regions()).len()
                            == program.region_tuple(declared.regions()).len()
                } else {
                    program.same_type(Some(actual), declared)
                }
            };
            // The capture names an existing reference binding, a newly borrowed
            // record place (`transition @inventory.roots[i]`), or a first-class
            // reference value (`let r: @T = @x; transition r`, `transition s.r`,
            // `transition get_ref(@x)`). Borrowed formals stay on
            // `CaptureReference`, explicit borrows observe the borrowed place
            // directly, and first-class references observe `Referent(descriptor)`.
            match self.node(id, local.initial_value)? {
                ExpressionNode::Name(path)
                    if slots[self.slot_of(id, slots, path)?].borrowed.is_some() =>
                {
                    let original = self.slot_of(id, slots, path)?;
                    if slots[original].erased {
                        return Err(reject(
                            id,
                            SourceOrigin::of(
                                self.typed.expression_table.source_span(local.initial_value),
                            ),
                            "reference capture of an erased binding",
                        ));
                    }
                    let value_type = slots[original].value_type;
                    if slots[original].borrowed != Some(*access)
                        || !matches_referent(self, value_type)
                    {
                        return fault("reference capture without matching storage and access");
                    }
                    return Ok((
                        Slot {
                            symbol: local.symbol,
                            value_type,
                            assignable: slots[original].assignable,
                            homed: slots[original].homed,
                            erased: false,
                            borrowed: Some(*access),
                            borrowed_regions: slots[original].borrowed_regions,
                        },
                        Statement::CaptureReference {
                            slot: self.next_slot(slots),
                            original,
                        },
                    ));
                }
                ExpressionNode::Borrow(borrow) => {
                    if borrow.access != *access {
                        return fault("reference capture without matching storage and access");
                    }
                    let expected = (!local.type_is_inferred).then_some(declared);
                    let value = self.expression(id, slots, borrow.target, expected)?;
                    let Some(value_type) = value.result else {
                        return fault("reference capture without matching storage and access");
                    };
                    if !matches_referent(self, value_type) {
                        return fault("reference capture without matching storage and access");
                    }
                    if matches!(value_type, ValueType::Rigid(_)) {
                        return unserved("reference capture of a rigid borrow");
                    }
                    let Some(root) =
                        crate::read::storage_path::root_slot(id, &value, &self.captures)?
                    else {
                        return fault("reference capture without a storage root");
                    };
                    if slots[root].erased {
                        return Err(reject(
                            id,
                            value.source,
                            "reference capture of an erased binding",
                        ));
                    }
                    let permitted = match *access {
                        language_core::ReferenceAccess::Shared => true,
                        language_core::ReferenceAccess::Mutable => {
                            slots[root].borrowed == Some(language_core::ReferenceAccess::Mutable)
                                || (slots[root].borrowed.is_none() && slots[root].assignable)
                        }
                        language_core::ReferenceAccess::WriteOnly => {
                            return Err(reject(
                                id,
                                value.source,
                                "reference capture of a write-only borrow",
                            ));
                        }
                    };
                    if !permitted {
                        return Err(crate::reject(
                            id,
                            value.source,
                            "cannot borrow immutable or shared storage mutably",
                        ));
                    }
                    let home = match (&value.kind, slots.get(root)) {
                        (ExpressionKind::Slot(_), Some(lender))
                            if matches!(lender.value_type, ValueType::Scalar(..))
                                && !lender.homed
                                && lender.borrowed.is_none() =>
                        {
                            let scalar = lender
                                .value_type
                                .scalar()
                                .ok_or_else(|| foreign(id, "scalar lender without its carrier"))?;
                            let storage = if Self::has_builtin_scalar_storage(scalar) {
                                self.plain_scalar_storage(id, scalar)?
                            } else {
                                let owner = *terminal_check_tables::row(
                                    &self.symbols,
                                    id,
                                    id,
                                    Construct::Machine,
                                )?;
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
                    let borrowed_regions = self.formed_loan_regions(id, slots, &value)?;
                    return Ok((
                        Slot {
                            symbol: local.symbol,
                            value_type,
                            assignable: false,
                            homed: matches!(value_type, ValueType::Scalar(..)),
                            erased: false,
                            borrowed: Some(*access),
                            borrowed_regions,
                        },
                        Statement::Observe {
                            slot: self.next_slot(slots),
                            value,
                            home,
                        },
                    ));
                }
                node @ (ExpressionNode::Name(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::Match(_)
                | ExpressionNode::Cast(_)) => {
                    let is_name = matches!(node, ExpressionNode::Name(_));
                    if let ExpressionNode::Name(path) = node {
                        let original = self.slot_of(id, slots, path)?;
                        if slots[original].erased {
                            return Err(reject(
                                id,
                                SourceOrigin::of(
                                    self.typed.expression_table.source_span(local.initial_value),
                                ),
                                "reference capture of an erased binding",
                            ));
                        }
                    }
                    let evaluated = self.expression(id, slots, local.initial_value, None)?;
                    let (value, descriptor_type) = match &evaluated.kind {
                        ExpressionKind::Referent(descriptor) => {
                            let Some(descriptor_type) = descriptor.result else {
                                return fault(if is_name {
                                    "reference capture without matching storage and access"
                                } else {
                                    "reference capture without an existing reference binding"
                                });
                            };
                            (evaluated, descriptor_type)
                        }
                        _ => {
                            let Some(descriptor_type) = evaluated.result else {
                                return fault(if is_name {
                                    "reference capture without matching storage and access"
                                } else {
                                    "reference capture without an existing reference binding"
                                });
                            };
                            let Some((referent, _)) =
                                self.reference_referent(id, descriptor_type)?
                            else {
                                return fault(if is_name {
                                    "reference capture without matching storage and access"
                                } else {
                                    "reference capture without an existing reference binding"
                                });
                            };
                            let wrapped = crate::body::Expression {
                                call_context: None,
                                source: evaluated.source,
                                result: Some(referent),
                                kind: ExpressionKind::Referent(Box::new(evaluated)),
                            };
                            (wrapped, descriptor_type)
                        }
                    };
                    let Some((referent, ref_access)) =
                        self.reference_referent(id, descriptor_type)?
                    else {
                        return fault(if is_name {
                            "reference capture without matching storage and access"
                        } else {
                            "reference capture without an existing reference binding"
                        });
                    };
                    if ref_access == terminal_psi::StructuralAccess::WriteOnlyBorrow
                        || *access == language_core::ReferenceAccess::WriteOnly
                    {
                        return Err(reject(
                            id,
                            value.source,
                            "reference capture of a write-only borrow",
                        ));
                    }
                    let matching_access = matches!(
                        (*access, ref_access),
                        (
                            language_core::ReferenceAccess::Shared,
                            terminal_psi::StructuralAccess::SharedBorrow
                        ) | (
                            language_core::ReferenceAccess::Mutable,
                            terminal_psi::StructuralAccess::MutableBorrow
                        )
                    );
                    if !matching_access || !matches_referent(self, referent) {
                        return fault("reference capture without matching storage and access");
                    }
                    if matches!(referent, ValueType::Rigid(_)) {
                        return unserved("reference capture of a rigid borrow");
                    }
                    if let Some(root) =
                        crate::read::storage_path::root_slot(id, &value, &self.captures)?
                        && slots[root].erased
                    {
                        return Err(reject(
                            id,
                            value.source,
                            "reference capture of an erased binding",
                        ));
                    }
                    let borrowed_regions = self.formed_loan_regions(id, slots, &value)?;
                    return Ok((
                        Slot {
                            symbol: local.symbol,
                            value_type: referent,
                            assignable: false,
                            homed: matches!(referent, ValueType::Scalar(..)),
                            erased: false,
                            borrowed: Some(*access),
                            borrowed_regions,
                        },
                        Statement::Observe {
                            slot: self.next_slot(slots),
                            value,
                            home: None,
                        },
                    ));
                }
                _ => return fault("reference capture without an existing reference binding"),
            }
        }
        if local.relevance != language_core::BindingRelevance::Relevant {
            return self.erased_local(id, slots, local);
        }
        if !local.initial_value.is_valid() {
            // `let x: T;` constructs the declared type's zero value. Lowering
            // records that actual initializer, and the checker proves its
            // default-domain obligations before observation. This is not an
            // assumed zero for genuinely uninitialized storage.
            let source = self
                .typed
                .symbols
                .symbol_provenance_source_span(local.symbol)
                .map_or(
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    SourceOrigin::of,
                );
            if !local.type_reference.is_valid() {
                return Err(reject(
                    id,
                    source,
                    "uninitialized local without a declared type",
                ));
            }
            let value_type = self.local_type(id, local.type_reference)?;
            if matches!(value_type, ValueType::Rigid(_)) {
                return Err(reject(id, source, "local of a rigid type"));
            }
            if self.zero_needs_field_construction(id, value_type)? {
                let value = self.zero_value(id, value_type, None, source)?;
                let slot = Slot {
                    symbol: local.symbol,
                    value_type,
                    assignable: local.is_mutable,
                    homed: false,
                    erased: false,
                    borrowed: None,
                    borrowed_regions: crate::body::Regions::NONE,
                };
                return Ok((
                    slot,
                    Statement::Bind {
                        slot: self.next_slot(slots),
                        value,
                    },
                ));
            }
            self.zero_established(id, value_type, None, source)?;
            let home = match value_type {
                ValueType::Rigid(_) => return Err(reject(id, source, "local of a rigid type")),
                // A policy changes arithmetic, but never excludes zero.
                // Domain-qualified scalars are routed through
                // `zero_needs_field_construction` above.
                ValueType::Scalar(_, qualification)
                    if qualification.domains.members().next().is_some() =>
                {
                    return fault("domain-qualified scalar zero-local skipped field construction");
                }
                ValueType::Record(_, _, _) => None,
                ValueType::Scalar(..) => Some(
                    self.typed
                        .normalized_type_identity_text(local.type_reference),
                )
                .filter(|identity| !identity.is_empty())
                .map(Some)
                .ok_or_else(|| foreign(id, "local type without an identity"))?,
            };
            let slot = Slot {
                symbol: local.symbol,
                value_type,
                assignable: local.is_mutable,
                homed: value_type.scalar().is_some(),
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            };
            return Ok((
                slot,
                Statement::Declare {
                    slot: self.next_slot(slots),
                    home,
                    source,
                },
            ));
        }
        // Only an authored annotation constrains the supplied value. An
        // inferred binding derives its complete type from the initializer,
        // including regions substituted through an actual parent value.
        let declared = if local.type_reference.is_valid() && !local.type_is_inferred {
            Some(self.local_type(id, local.type_reference)?)
        } else {
            None
        };
        let init_expected = if local.is_mutable {
            declared.map(|expected| self.match_arm_expected(id, expected, false))
        } else {
            declared
        };
        let mut value = if local.type_is_inferred {
            self.inferred_initializer(
                id,
                slots,
                local.initial_value,
                local.type_reference,
                local.is_mutable,
            )?
        } else {
            self.initializer(
                id,
                slots,
                local.initial_value,
                init_expected,
                local.is_mutable,
            )?
        };
        if !local.is_operand_capture {
            crate::lower::operational::boundary(&mut value);
        }
        let Some(value_type) = value
            .result
            .or_else(|| value.diverges().then_some(declared).flatten())
        else {
            return Err(reject(id, value.source, "local bound to a Unit call"));
        };
        // A borrowed formal already addresses its referent, so reading `$v`
        // lowers to the same slot. An inferred binding may copy that value;
        // without an explicit dereference, an immutable binding aliases the
        // existing reference via `CaptureReference`.
        if declared.is_none()
            && let ExpressionKind::Slot(named) = value.kind
            && slots[named].borrowed.is_some()
            && !matches!(self.node(id, local.initial_value)?,
                ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference)
        {
            if !local.is_mutable {
                return Ok((
                    Slot {
                        symbol: local.symbol,
                        value_type: slots[named].value_type,
                        assignable: slots[named].assignable,
                        homed: slots[named].homed,
                        erased: false,
                        borrowed: slots[named].borrowed,
                        borrowed_regions: slots[named].borrowed_regions,
                    },
                    Statement::CaptureReference {
                        slot: self.next_slot(slots),
                        original: named,
                    },
                ));
            }
            // Every user-written `mutable` local carries a declared type
            // (`MissingLocalTypeAnnotation`); only synthetic immutable hoists
            // omit one. A mutable unannotated reference binding is therefore a
            // broken upstream handoff.
            return fault("mutable local bound to a reference without a declared type");
        }
        // domains.md, "Literals and expected types": "An expected type
        // selects the carrier in which an anonymous literal lands. It never
        // inserts a domain cast", and "An annotated `let` is no exception".
        // So `let x: u32 in Wrapping = 5;` binds a plain `u32` to a
        // Wrapping local, which only a cast does.
        if let Some(declared) = declared {
            let agrees = if local.is_mutable {
                self.assigns_to_mutable_local(id, Some(value_type), declared)
            } else {
                self.agrees(Some(value_type), Some(declared))
            };
            if !agrees {
                match self.transport_record_expression(id, value, declared) {
                    Ok(transported) => value = transported,
                    Err(original) => {
                        return Err(self.mistyped(
                            id,
                            original.source,
                            crate::read::rejections::Destination::Local,
                            Some(declared),
                            Some(value_type),
                            "local initializer type",
                        ));
                    }
                }
            }
        }
        // A bottom initializer produces no value, but the declared local
        // keeps its annotation for source checking after the call. Keep
        // existing inferred regions when the ordinary carriers already agree.
        let value = if declared.is_some() && !value.diverges() {
            let literal_from_same =
                match self.typed.expression_table.expression(local.initial_value) {
                    ExpressionNode::StructLiteral(literal) => {
                        let chosen = if literal.application_type.is_valid() {
                            literal.application_type
                        } else {
                            self.typed
                                .expression_table
                                .constructed_value_type_reference(local.initial_value)
                        };
                        chosen.is_valid()
                            && (chosen == local.type_reference
                                || self.typed.normalized_type_identity(chosen)
                                    == self.typed.normalized_type_identity(local.type_reference))
                    }
                    _ => false,
                };
            if literal_from_same {
                value
            } else {
                self.require_value_indices(id, slots, value, local.type_reference)?
            }
        } else {
            value
        };
        let value_type = if local.is_mutable {
            match declared {
                Some(declared) => declared,
                None => self.open_mutable_local_type(id, value_type),
            }
        } else {
            declared
                .filter(|declared| declared.erased() != value_type.erased())
                .unwrap_or(value_type)
        };
        // Matching a non-copy field through a borrowed root observes the place.
        // Moving it into a value local would leave a hole in the lender.
        if local.role == language_core::LocalBindingRole::DispatchSubject
            && let ValueType::Record(record, _, _) = value_type
            && !self.data_type(id, record)?.is_copyable()
            && let Some(root) = crate::read::storage_path::root_slot(id, &value, &self.captures)?
            && let Some(access) = slots[root].borrowed
        {
            return Ok((
                Slot {
                    symbol: local.symbol,
                    value_type,
                    assignable: false,
                    homed: false,
                    erased: false,
                    borrowed: Some(access),
                    borrowed_regions: slots[root].borrowed_regions,
                },
                Statement::Observe {
                    slot: self.next_slot(slots),
                    value,
                    home: None,
                },
            ));
        }
        let slot = Slot {
            symbol: local.symbol,
            value_type,
            assignable: local.is_mutable,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        };
        Ok((
            slot,
            Statement::Bind {
                slot: self.next_slot(slots),
                value,
            },
        ))
    }

    /// The slot a new binding takes. Inside a body statement that holds
    /// block values, slots after the body's are numbered in reading order,
    /// so a block local and the statement's own binding never share one.
    pub(in crate::read) fn next_slot(&self, slots: &[Slot]) -> usize {
        if self.block_slots.is_empty() {
            slots.len()
        } else {
            self.block_slot_base + self.block_slots.len()
        }
    }

    /// Extend `scope`, the slots of a block being read, with the slots block
    /// values inside it have bound since: they are not visible, by symbol,
    /// but they occupy their numbers.
    fn adopt_block_slots(&self, scope: &mut Vec<Slot>) {
        let start = scope.len().saturating_sub(self.block_slot_base);
        scope.extend(
            self.block_slots
                .iter()
                .skip(start)
                .map(|(slot, _)| slot.clone()),
        );
    }

    /// A block value, `0 -> { let port: u32 = 1; port }`: its statements are
    /// read as a body's are, in a scope that adds each block local after its
    /// own initializer, and then its final value with the expected type of
    /// the arm (`wiki/spec/language/patterns.md`: "a comma separates each arm
    /// from the next, including after a block-valued arm"). The locals end
    /// with the block: no slot list outside it names them, and the arm's
    /// edge out of its dispatch ends their storage.
    pub(in crate::read) fn block_value(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        block: &crate::source_state::expression::TableBlockExpression,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<crate::Expression> {
        if slots.len() < self.block_slot_base
            || slots.len() - self.block_slot_base > self.block_slots.len()
        {
            return Err(foreign(id, "a block value outside a body statement"));
        }
        let mut scope = slots.to_vec();
        self.adopt_block_slots(&mut scope);
        let floor = self.block_floor.replace(scope.len());
        let static_truths_len = self.static_truths.len();
        let read = self.block_statements(id, &mut scope, block, expected, source);
        self.static_truths.truncate(static_truths_len);
        self.block_floor = floor;
        read
    }

    fn block_statements(
        &mut self,
        id: MachineId,
        scope: &mut Vec<Slot>,
        block: &crate::source_state::expression::TableBlockExpression,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<crate::Expression> {
        use crate::body::ArmGuard;
        use crate::publication::selection_questions::TransitionRead;

        let typed = self.typed;
        let machine_symbol =
            *terminal_check_tables::row(&self.symbols, id, id, Construct::Machine)?;
        let machine_result =
            terminal_check_tables::row(&self.signatures, id, id, Construct::Machine)?.result;
        let block_statements = typed.statement_table.statements(block.statements);
        let mut statements = Vec::with_capacity(block_statements.len());
        let mut completed = false;
        let mut statically_completed = false;
        let mut position = 0;
        while let Some(statement) = block_statements.get(position) {
            let handle = block.statements.handle_at(
                u32::try_from(position)
                    .map_err(|_| foreign(id, "statement position exceeds its source arena"))?,
            );
            if statically_completed && let StatementNode::Transition(transition) = statement {
                let read = match transition.guard {
                    crate::source_state::statement::TransitionGuardNode::When(guard)
                        if matches!(
                            self.read_static_truth(
                                id,
                                machine_symbol,
                                guard,
                                crate::read::types::Reading::Value,
                            )?,
                            Some(crate::read::types::TypeTruth::Known(_))
                        ) =>
                    {
                        TransitionRead::Guard
                    }
                    _ => TransitionRead::None,
                };
                self.completed_operators
                    .record_transition(machine_symbol, handle, read);
                position += 1;
                continue;
            }
            if completed {
                return Err(reject(id, source, "statement after an unconditional arm"));
            }
            let read = match statement {
                StatementNode::Assignment(assignment) => self.assignment(id, scope, assignment)?,
                StatementNode::Call(call) => Statement::Evaluate {
                    expression: self.call_statement_at(id, scope, handle)?,
                    discards_result: call.discards_result,
                },
                StatementNode::Evaluate {
                    expression,
                    discards_result,
                } => self.evaluated_expression(id, scope, *expression, *discards_result)?,
                StatementNode::Expression(expression) => {
                    self.evaluated_expression(id, scope, *expression, false)?
                }
                StatementNode::LocalData(local)
                    if local.role == language_core::LocalBindingRole::RecordPattern =>
                {
                    match self.record_pattern(id, scope, local)? {
                        Some(statement) => statement,
                        None => {
                            position += 1;
                            continue;
                        }
                    }
                }
                StatementNode::LocalData(local)
                    if local.role == language_core::LocalBindingRole::AtomicObservedResult =>
                {
                    let (slot, statement) = self
                        .atomic_binding(id, scope, local, block_statements.get(position + 1))
                        .map_err(|refusal| {
                            self.read_failure_at(refusal, local.symbol, "the local binding")
                        })?;
                    self.adopt_block_slots(scope);
                    scope.push(slot.clone());
                    self.block_slots
                        .push((slot, local.name.as_str().to_owned()));
                    position += 1;
                    statement
                }
                StatementNode::LocalData(local) => {
                    let checks =
                        self.type_const_argument_checks(id, scope, local)
                            .map_err(|refusal| {
                                self.read_failure_at(refusal, local.symbol, "the local binding")
                            })?;
                    statements.extend(checks);
                    let (slot, statement) = self.local(id, scope, local).map_err(|refusal| {
                        self.read_failure_at(refusal, local.symbol, "the local binding")
                    })?;
                    if !local.is_mutable
                        && let Some(truth) = self.static_truth(local.initial_value)
                    {
                        self.static_truths.push((local.symbol, truth));
                    }
                    self.adopt_block_slots(scope);
                    scope.push(slot.clone());
                    self.block_slots
                        .push((slot, local.name.as_str().to_owned()));
                    statement
                }
                StatementNode::Transition(transition) if self.case_arm(transition) => {
                    let (dispatch, taken) = self.dispatch(
                        id,
                        scope,
                        block.statements.handles().skip(position),
                        machine_result,
                    )?;
                    completed = true;
                    position += taken.saturating_sub(1);
                    dispatch
                }
                StatementNode::Transition(transition) => {
                    let decided = match transition.guard {
                        crate::source_state::statement::TransitionGuardNode::When(guard) => {
                            self.static_truth(guard)
                        }
                        crate::source_state::statement::TransitionGuardNode::Always => None,
                    };
                    self.completed_operators.record_transition(
                        machine_symbol,
                        handle,
                        if decided == Some(false) {
                            TransitionRead::Guard
                        } else {
                            TransitionRead::GuardAndTarget
                        },
                    );
                    if decided == Some(false) {
                        self.transition_predicate(id, scope, transition)?;
                        position += 1;
                        continue;
                    }
                    let (guard, target) = self.transition(id, scope, handle, machine_result)?;
                    let guard = match (decided, guard) {
                        (Some(true), _) => {
                            statically_completed = true;
                            ArmGuard::Always
                        }
                        (_, None) => ArmGuard::Always,
                        (_, Some(condition)) if transition.ends_dispatch => {
                            ArmGuard::Final(condition)
                        }
                        (_, Some(condition)) => ArmGuard::When(condition),
                    };
                    completed = guard.closes_dispatch();
                    Statement::Arm {
                        guard,
                        target,
                        source: SourceOrigin::of(transition.source_span),
                    }
                }
                StatementNode::Assembly(_) | StatementNode::AssemblyFact(_) => {
                    return Err(reject(
                        id,
                        source,
                        "an assembly statement inside a block value",
                    ));
                }
            };
            self.adopt_block_slots(scope);
            statements.push(read);
            position += 1;
        }
        let value = if self.typed.expression_table.expression_is_valid(block.tail) {
            if completed {
                return Err(reject(
                    id,
                    SourceOrigin::of(typed.expression_table.source_span(block.tail)),
                    "statement after an unconditional arm",
                ));
            }
            Some(Box::new(self.expression(id, scope, block.tail, expected)?))
        } else {
            None
        };
        Ok(crate::Expression {
            call_context: None,
            result: value.as_ref().and_then(|value| value.result),
            kind: ExpressionKind::Block { statements, value },
            source,
        })
    }

    /// `let x [erased]: T = term;`. The initializer is the term the binding
    /// names (contracts.md, "Explicit erased bindings": "Construction
    /// supplies the erased term"); nothing is evaluated.
    fn erased_local(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        local: &TableLocalData,
    ) -> Checked<(Slot, Statement)> {
        let unserved = |what| Err(refuse_at(id, Unserved::Statement(what)));
        if !local.initial_value.is_valid() {
            return Err(reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "erased local without an initializer",
            ));
        }
        // An erased local of data indexed by values is evidence. Its
        // initializer is the mathematical signature's to read; here the
        // local is a witness nothing reads (`families::evidence_witness`).
        if local.type_reference.is_valid() && self.names_indexed_data(local.type_reference) {
            if let Some(&owner) = self.symbols.get(id) {
                self.complete_index_operators(id, owner, local.type_reference)?;
            }
            let value_type = crate::read::families::evidence_witness();
            let slot = Slot {
                symbol: local.symbol,
                value_type,
                assignable: false,
                homed: false,
                erased: true,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            };
            let term = crate::body::Expression {
                call_context: None,
                kind: crate::body::ExpressionKind::Boolean(true),
                result: Some(value_type),
                source: SourceOrigin::of(
                    self.typed.expression_table.source_span(local.initial_value),
                ),
            };
            return Ok((
                slot,
                Statement::Witness {
                    slot: self.next_slot(slots),
                    term,
                },
            ));
        }
        let declared = if local.type_reference.is_valid() {
            Some(self.local_type(id, local.type_reference)?)
        } else {
            None
        };
        if declared.is_some_and(|declared| declared.scalar().is_none()) {
            return unserved("erased local of a data type");
        }
        let term = self.erased_term(
            id,
            slots,
            local.initial_value,
            declared.and_then(ValueType::scalar),
        )?;
        let Some(value_type) = term.result else {
            return Err(reject(
                id,
                term.source,
                "erased local initializer has no value type",
            ));
        };
        if declared.is_some_and(|declared| declared != value_type) {
            return Err(reject(id, term.source, "local initializer type"));
        }
        let slot = Slot {
            symbol: local.symbol,
            value_type,
            assignable: false,
            homed: false,
            erased: true,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        };
        Ok((
            slot,
            Statement::Witness {
                slot: self.next_slot(slots),
                term,
            },
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{
        TableAtomicExpression, TableBlockExpression, TableBorrowExpression, TableNamePath,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::statement::{
        AssemblyFactKind, TableAssemblyFact, TableTransition, TransitionExit, TransitionGuardNode,
        TransitionTargetNode,
    };
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use language_core::atomic::{
        AtomicExpressionResultCustody, AtomicOrderingPlan, MemoryOrdering,
    };
    use language_core::{BindingRelevance, LocalBindingRole, ReferenceAccess};
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    use symbols::{BuiltinTypeAtom, SymbolHandle, SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;
    use terminal_psi::AtomicAccessEvent;

    fn name_expr(typed: &mut TypedTrees, symbol: SymbolHandle, text: &str) -> ExpressionHandle {
        let mut names = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut names, Identifier::generated(text));
        let mut syms = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member_symbol(&mut syms, symbol);
        typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath::new(
                names, syms, symbol, symbol,
            )))
    }

    #[test]
    fn block_value_lowers_atomic_observed_result_and_rejects_unpaired_twin() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Machine, SymbolNameRef::Static("entry")),
                (SymbolKind::Local, SymbolNameRef::Static("cell")),
                (SymbolKind::Local, SymbolNameRef::Static("prior")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let entry_sym = handles[handles.len() - 3];
        let cell_sym = handles[handles.len() - 2];
        let prior_sym = handles[handles.len() - 1];

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let atomic_u32_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::AtomicU32)
            .expect("AtomicU32");
        let u32_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .expect("u32");
        let atomic_u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: atomic_u32_sym,
            name: Identifier::generated("AtomicU32"),
        });
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_sym,
            name: Identifier::generated("u32"),
        });
        let cell_expr = name_expr(&mut typed, cell_sym, "cell");
        let prior_expr = name_expr(&mut typed, prior_sym, "prior");
        let zero = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::zero(),
        ));
        let swap_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Atomic(TableAtomicExpression {
                    value: zero,
                    exchange_operands: None,
                    result: prior_expr,
                    ordering: AtomicOrderingPlan::Swap(MemoryOrdering::ReceivePublish),
                    result_custody: AtomicExpressionResultCustody::Scalar,
                }));
        let observed_local = TableLocalData {
            role: LocalBindingRole::AtomicObservedResult,
            symbol: prior_sym,
            name: Identifier::generated("prior"),
            type_reference: u32_ref,
            initial_value: zero,
            is_mutable: false,
            type_is_inferred: false,
            is_operand_capture: false,
            relevance: BindingRelevance::Relevant,
            ..Default::default()
        };
        let paired_stmts = typed.statement_table.insert_statements([
            StatementNode::LocalData(observed_local.clone()),
            StatementNode::Assignment(TableAssignment {
                target: cell_expr,
                value: swap_expr,
            }),
        ]);
        let unpaired_stmts = typed
            .statement_table
            .insert_statements([StatementNode::LocalData(observed_local)]);

        let mut program = Program::new(&typed, false);
        let id = program.reserve_row(entry_sym).expect("reserve entry");
        program
            .signatures
            .get_mut(id)
            .expect("signature row")
            .result = Some(ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"),
        )));
        let cell_ty = program
            .atomic_type(id, atomic_u32_ref)
            .expect("atomic cell type")
            .expect("atomic cell");
        let slots = [Slot {
            symbol: cell_sym,
            value_type: cell_ty,
            assignable: true,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        program.block_slot_base = slots.len();
        let source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);

        // Positive twin: paired `AtomicObservedResult` + `Swap` assignment inside a block value.
        let lowered = program
            .block_value(
                id,
                &slots,
                &TableBlockExpression {
                    statements: paired_stmts,
                    tail: prior_expr,
                },
                None,
                source,
            )
            .expect("paired atomic observed result inside a block value must lower");
        assert!(matches!(
            lowered.kind,
            ExpressionKind::Block {
                ref statements,
                value: Some(ref tail),
            } if matches!(
                statements.as_slice(),
                [Statement::Bind {
                    slot: 1,
                    value: crate::Expression {
                        kind: ExpressionKind::Atomic(crate::body::AtomicOperation::Access(
                            crate::body::AtomicAccess {
                                event: AtomicAccessEvent::Swap {
                                    ordering: MemoryOrdering::ReceivePublish,
                                    ..
                                },
                                ..
                            }
                        )),
                        ..
                    },
                }]
            ) && matches!(tail.kind, ExpressionKind::Slot(1))
        ));

        // Negative twin: unpaired `AtomicObservedResult` inside a block value is rejected.
        program.block_slots.clear();
        program.block_slot_base = slots.len();
        let unpaired = program
            .block_value(
                id,
                &slots,
                &TableBlockExpression {
                    statements: unpaired_stmts,
                    tail: prior_expr,
                },
                None,
                source,
            )
            .expect_err("unpaired atomic observed result inside a block value must be rejected");
        assert_eq!(unpaired.reason, RefusalReason::Violation);
    }

    #[test]
    fn statement_reader_classifies_foreign_violation_and_unsupported() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Machine, SymbolNameRef::Static("entry")),
                (SymbolKind::Local, SymbolNameRef::Static("erased_slot")),
                (SymbolKind::Local, SymbolNameRef::Static("val")),
                (SymbolKind::Local, SymbolNameRef::Static("fresh")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let entry_sym = handles[handles.len() - 5];
        let erased_sym = handles[handles.len() - 4];
        let val_sym = handles[handles.len() - 3];
        let fresh_sym = handles[handles.len() - 2];
        let rigid_sym = handles[handles.len() - 1];

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .expect("u32");
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_sym,
            name: Identifier::generated("u32"),
        });
        let rigid_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: rigid_sym,
            name: Identifier::generated("T"),
        });
        let shared_u32_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: u32_ref,
                access: ReferenceAccess::Shared,
                lifetime: None,
            });

        let erased_expr = name_expr(&mut typed, erased_sym, "erased_slot");
        let val_expr = name_expr(&mut typed, val_sym, "val");
        let zero = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::zero(),
        ));
        let bool_true = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let shared_borrow =
            typed
                .expression_table
                .insert(ExpressionNode::Borrow(TableBorrowExpression {
                    access: ReferenceAccess::Shared,
                    target: val_expr,
                }));
        let non_call_stmt = typed
            .statement_table
            .insert(StatementNode::Expression(bool_true));
        let asm_stmts = typed
            .statement_table
            .insert_statements([StatementNode::AssemblyFact(TableAssemblyFact {
                kind: AssemblyFactKind::Requires,
                fact: Default::default(),
            })]);
        let terminal_target = typed
            .statement_table
            .insert_transition_target(TransitionTargetNode::Terminal);
        let trailing_stmts = typed.statement_table.insert_statements([
            StatementNode::Transition(TableTransition {
                has_row_guard: false,
                patterns: arena::HandleSpan::empty(),
                target: terminal_target,
                continuation: Default::default(),
                guard: TransitionGuardNode::Always,
                proof_selectors: arena::HandleSpan::empty(),
                exit: TransitionExit::Ordinary,
                subject_count: 0,
                ends_dispatch: false,
                source_span: source_text::SourceSpan::default(),
            }),
            StatementNode::Expression(bool_true),
        ]);

        let mut program = Program::new(&typed, false);
        let id = program.reserve_row(entry_sym).expect("reserve entry");
        program.scope.push((
            rigid_sym,
            ValueType::Rigid(terminal_check_tables::values::RigidType(0)),
        ));

        let u32_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"),
        ));
        let slots = [
            Slot {
                symbol: erased_sym,
                value_type: u32_ty,
                assignable: false,
                homed: false,
                erased: true,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
            Slot {
                symbol: val_sym,
                value_type: u32_ty,
                assignable: true,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
        ];

        let local_err = |program: &mut Program<'_>, local: &TableLocalData| {
            program.local(id, &slots, local).map(drop).unwrap_err()
        };

        // ForeignIdentity: non-Call statement, AssemblyRegister with initializer,
        // DispatchObservation role, invalid local symbol, reflected_query_origin,
        // non-borrow/non-name reference capture, and block_value with out-of-range block_slot_base.
        assert_eq!(
            program
                .call_statement_at(id, &slots, non_call_stmt)
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            local_err(
                &mut program,
                &TableLocalData {
                    role: LocalBindingRole::AssemblyRegister,
                    symbol: fresh_sym,
                    initial_value: zero,
                    is_mutable: true,
                    ..Default::default()
                }
            )
            .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            local_err(
                &mut program,
                &TableLocalData {
                    role: LocalBindingRole::DispatchObservation,
                    symbol: fresh_sym,
                    ..Default::default()
                }
            )
            .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            local_err(
                &mut program,
                &TableLocalData {
                    role: LocalBindingRole::Value,
                    symbol: SymbolHandle::invalid(),
                    ..Default::default()
                }
            )
            .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            local_err(
                &mut program,
                &TableLocalData {
                    role: LocalBindingRole::Value,
                    symbol: fresh_sym,
                    reflected_query_origin: Some(Default::default()),
                    ..Default::default()
                }
            )
            .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            local_err(
                &mut program,
                &TableLocalData {
                    role: LocalBindingRole::DispatchSubject,
                    symbol: fresh_sym,
                    type_reference: shared_u32_ref,
                    initial_value: zero,
                    is_mutable: false,
                    relevance: BindingRelevance::Relevant,
                    ..Default::default()
                }
            )
            .reason,
            RefusalReason::ForeignIdentity
        );
        program.block_slot_base = slots.len() + 5;
        assert_eq!(
            program
                .block_value(
                    id,
                    &slots,
                    &TableBlockExpression {
                        statements: arena::HandleSpan::empty(),
                        tail: ExpressionHandle::invalid(),
                    },
                    None,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                )
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );

        // Violation: assignment to an erased slot, non-place assignment, uninitialized local
        // without declared type, uninitialized rigid local, assembly inside block value,
        // statement after unconditional arm, erased local without initializer or with mistyped
        // initializer.
        assert_eq!(
            program
                .assignment(
                    id,
                    &slots,
                    &TableAssignment {
                        target: erased_expr,
                        value: zero,
                    }
                )
                .unwrap_err()
                .reason,
            RefusalReason::Violation
        );
        let non_place = program
            .assignment(
                id,
                &slots,
                &TableAssignment {
                    target: zero,
                    value: zero,
                },
            )
            .unwrap_err();
        assert_eq!(non_place.reason, RefusalReason::Violation);
        assert_eq!(non_place.detail, "assignment to a projected place");
        let no_type = local_err(
            &mut program,
            &TableLocalData {
                role: LocalBindingRole::Value,
                symbol: fresh_sym,
                type_reference: TypeReferenceHandle::invalid(),
                initial_value: ExpressionHandle::invalid(),
                relevance: BindingRelevance::Relevant,
                ..Default::default()
            },
        );
        assert_eq!(no_type.reason, RefusalReason::Violation);
        assert_eq!(
            no_type.detail,
            "uninitialized local without a declared type"
        );
        program.reading_schema = true;
        let rigid_uninit = local_err(
            &mut program,
            &TableLocalData {
                role: LocalBindingRole::Value,
                symbol: fresh_sym,
                type_reference: rigid_ref,
                initial_value: ExpressionHandle::invalid(),
                relevance: BindingRelevance::Relevant,
                ..Default::default()
            },
        );
        program.reading_schema = false;
        assert_eq!(rigid_uninit.reason, RefusalReason::Violation);
        program.block_slot_base = slots.len();
        assert_eq!(
            program
                .block_value(
                    id,
                    &slots,
                    &TableBlockExpression {
                        statements: asm_stmts,
                        tail: ExpressionHandle::invalid(),
                    },
                    None,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                )
                .unwrap_err()
                .reason,
            RefusalReason::Violation
        );
        assert_eq!(
            program
                .block_value(
                    id,
                    &slots,
                    &TableBlockExpression {
                        statements: trailing_stmts,
                        tail: ExpressionHandle::invalid(),
                    },
                    None,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                )
                .unwrap_err()
                .reason,
            RefusalReason::Violation
        );
        assert_eq!(
            local_err(
                &mut program,
                &TableLocalData {
                    role: LocalBindingRole::Value,
                    symbol: fresh_sym,
                    type_reference: u32_ref,
                    initial_value: ExpressionHandle::invalid(),
                    relevance: BindingRelevance::Erased,
                    ..Default::default()
                }
            )
            .reason,
            RefusalReason::Violation
        );
        assert_eq!(
            local_err(
                &mut program,
                &TableLocalData {
                    role: LocalBindingRole::Value,
                    symbol: fresh_sym,
                    type_reference: u32_ref,
                    initial_value: bool_true,
                    relevance: BindingRelevance::Erased,
                    ..Default::default()
                }
            )
            .reason,
            RefusalReason::Violation
        );

        // Positive: scalar borrow capture now lowers to `Statement::Observe` with a homed scalar slot.
        let (scalar_slot, scalar_stmt) = program
            .local(
                id,
                &slots,
                &TableLocalData {
                    role: LocalBindingRole::DispatchSubject,
                    symbol: fresh_sym,
                    type_reference: shared_u32_ref,
                    initial_value: shared_borrow,
                    is_mutable: false,
                    relevance: BindingRelevance::Relevant,
                    ..Default::default()
                },
            )
            .expect("scalar borrow capture must lower to Observe");
        assert_eq!(scalar_slot.borrowed, Some(ReferenceAccess::Shared));
        assert!(scalar_slot.homed);
        assert!(matches!(
            scalar_stmt,
            Statement::Observe {
                slot: 2,
                home: Some(_),
                ..
            }
        ));

        // Positive: immutable inferred local bound to an existing borrowed slot
        // aliases via `CaptureReference`; mutable unannotated reference local
        // cannot be authored (parser requires a type annotation on named locals)
        // so it is refused as `ForeignIdentity`.
        let borrowed_slots = [Slot {
            symbol: val_sym,
            value_type: u32_ty,
            assignable: false,
            homed: true,
            erased: false,
            borrowed: Some(ReferenceAccess::Shared),
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let (aliased_slot, aliased_stmt) = program
            .local(
                id,
                &borrowed_slots,
                &TableLocalData {
                    role: LocalBindingRole::Value,
                    symbol: fresh_sym,
                    type_reference: TypeReferenceHandle::invalid(),
                    type_is_inferred: true,
                    initial_value: val_expr,
                    is_mutable: false,
                    relevance: BindingRelevance::Relevant,
                    ..Default::default()
                },
            )
            .expect("immutable inferred reference local aliases via CaptureReference");
        assert_eq!(aliased_slot.borrowed, Some(ReferenceAccess::Shared));
        assert!(aliased_slot.homed);
        assert!(matches!(
            aliased_stmt,
            Statement::CaptureReference {
                slot: 1,
                original: 0
            }
        ));
        let mutable_alias = program
            .local(
                id,
                &borrowed_slots,
                &TableLocalData {
                    role: LocalBindingRole::Value,
                    symbol: fresh_sym,
                    type_reference: TypeReferenceHandle::invalid(),
                    type_is_inferred: true,
                    initial_value: val_expr,
                    is_mutable: true,
                    relevance: BindingRelevance::Relevant,
                    ..Default::default()
                },
            )
            .map(drop)
            .unwrap_err();
        assert_eq!(mutable_alias.reason, RefusalReason::ForeignIdentity);
    }
}
