//! Preserve an operator choice made by the actual body or contract reader.
use super::calls::identity;

use crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic as Intrinsic;
use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Binding;
use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
use crate::source_state::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator,
};
use crate::source_state::types::TypeReferenceHandle;
use language_core::OperatorSpelling;
use semantic_vocabulary::{MachineId, ScalarType};
use symbols::{BuiltinTypeAtom, SymbolHandle};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

use crate::body::{Expression, ExpressionKind, Policy, Qualification, ValueType};
use crate::read::Program;
use crate::read::clause_terms::ClauseUse;

/// Machine contracts name their entry State; source traversal owns the
/// same clause under its uniquely registered machine declaration.
fn operator_owner(
    typed: &crate::source_state::TypedTrees,
    source_owner: SymbolHandle,
) -> SymbolHandle {
    typed
        .unique_machine_by_entry_state_symbol(source_owner)
        .map_or(source_owner, |(declaration, _)| declaration.symbol)
}

impl Program<'_> {
    /// Disjuncts that static type equations decide false are not read
    /// (`guarded_false`). Record them so source capture skips the same
    /// subtrees, and complete each `||` the reader resolved around them.
    pub(in crate::read) fn skip_vacuous_disjuncts(
        &mut self,
        machine: MachineId,
        source_owner: SymbolHandle,
        disjunction: ExpressionHandle,
        vacuous: &[ExpressionHandle],
    ) -> Checked<()> {
        if let ExpressionNode::Binary(binary) = self.typed.expression_table.expression(disjunction)
            && binary.operator == BinaryOperator::Or
        {
            let boolean = self.operator_operand_reference(ValueType::plain(ScalarType::Boolean));
            let (left, right) = (binary.left, binary.right);
            self.complete_builtin_operator(machine, source_owner, disjunction, &[boolean; 2])?;
            let mut pending = Vec::new();
            if left.is_valid() {
                pending.push(left);
            }
            if right.is_valid() {
                pending.push(right);
            }
            while let Some(expression) = pending.pop() {
                if let ExpressionNode::Binary(binary) =
                    self.typed.expression_table.expression(expression)
                    && binary.operator == BinaryOperator::Or
                {
                    let (left, right) = (binary.left, binary.right);
                    self.complete_builtin_operator(
                        machine,
                        source_owner,
                        expression,
                        &[boolean; 2],
                    )?;
                    if left.is_valid() {
                        pending.push(left);
                    }
                    if right.is_valid() {
                        pending.push(right);
                    }
                }
            }
        }
        if !vacuous.is_empty() {
            let owner = operator_owner(self.typed, source_owner);
            for &disjunct in vacuous {
                self.completed_operators.record_vacuous(owner, disjunct);
            }
        }
        Ok(())
    }

    /// Complete only the static proposition this reader actually evaluated.
    /// Folding its result must retain the operator questions of its operands,
    /// including a guard whose known-false branch is never read as a value.
    pub(in crate::read) fn read_static_truth(
        &mut self,
        machine: MachineId,
        owner: SymbolHandle,
        expression: ExpressionHandle,
        reading: crate::read::types::Reading,
    ) -> Checked<Option<crate::read::types::TypeTruth>> {
        let (truth, operators) = self.type_truth_operators(expression, reading);
        if !matches!(truth, Some(crate::read::types::TypeTruth::Known(_))) || operators.is_empty() {
            return Ok(truth);
        }
        let boolean = self.operator_operand_reference(ValueType::plain(ScalarType::Boolean));
        for operator in operators {
            self.complete_operator(
                machine,
                owner,
                operator.expression(),
                &[boolean; 2],
                operator.is_type_equation(),
            )?;
        }
        Ok(truth)
    }

    /// A formed equality between types keeps its intrinsic source meaning
    /// when its remaining const-index obligations become scalar predicates.
    pub(in crate::read) fn complete_type_equation(
        &mut self,
        machine: MachineId,
        owner: SymbolHandle,
        expression: ExpressionHandle,
    ) -> Checked<()> {
        self.complete_operator(machine, owner, expression, &[None, None], true)
    }

    pub(in crate::read) fn complete_anonymous_operators(
        &mut self,
        machine: MachineId,
        owner: SymbolHandle,
        operators: &[ExpressionHandle],
    ) -> Checked<()> {
        for &expression in operators {
            self.complete_builtin_operator(machine, owner, expression, &[None, None])?;
        }
        Ok(())
    }

    /// Reuse the retained source type of a successfully read operand. No type
    /// or declaration is manufactured when its source reference is absent.
    pub(in crate::read) fn operator_operand_reference(
        &self,
        operand: ValueType,
    ) -> Option<TypeReferenceHandle> {
        if let ValueType::Record(record, Qualification::NONE, _) = operand {
            return self
                .record_sources
                .get(record)
                .and_then(|source| source.application.as_ref())
                .map(|application| application.reference)
                .filter(|reference| {
                    self.typed
                        .type_reference_table
                        .contains_type_reference(*reference)
                });
        }
        let ValueType::Scalar(scalar, qualification) = operand else {
            return None;
        };
        if !qualification.domains.is_empty() {
            return None;
        }
        let atom = match scalar {
            ScalarType::Boolean => BuiltinTypeAtom::Bool,
            ScalarType::Integer(integer) if integer.is_address() => BuiltinTypeAtom::Address,
            ScalarType::Integer(integer) => {
                if qualification.policy.is_none()
                    && let Some(semantic_vocabulary::IntegerWidth::Parameter(parameter)) =
                        integer.width()
                {
                    return self
                        .width_parameter_reference(integer.sign(), parameter)
                        .or_else(|| self.scope_scalar_reference(scalar));
                }
                if integer.carrier() == semantic_vocabulary::IntegerCarrier::Unbounded {
                    BuiltinTypeAtom::UnboundedInteger(integer.sign())
                } else {
                    BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::new(
                        integer.sign(),
                        integer.bits()?.into(),
                    )?)
                }
            }
            ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => {
                BuiltinTypeAtom::F32
            }
            ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => {
                BuiltinTypeAtom::F64
            }
            ScalarType::Callable(_) => return None,
        };
        let found = self
            .typed
            .symbols
            .builtin_atom_symbol(atom)
            .and_then(|symbol| {
                self.typed
                    .type_reference_table
                    .find_arithmetic_result_type_reference(
                        symbol,
                        match qualification.policy {
                            None => numerics::arithmetic::ArithmeticDomain::Exact,
                            Some(Policy::Wrapping) => {
                                numerics::arithmetic::ArithmeticDomain::Wrapping
                            }
                            Some(Policy::Saturating) => {
                                numerics::arithmetic::ArithmeticDomain::Saturating
                            }
                            Some(Policy::Trapping) => {
                                numerics::arithmetic::ArithmeticDomain::Trapping
                            }
                        },
                    )
            });
        found.or_else(|| {
            qualification
                .policy
                .is_none()
                .then(|| self.scope_scalar_reference(scalar))
                .flatten()
        })
    }

    /// A carrier-family alternative binds a type parameter `T` to a symbolic
    /// integer carrier (`i<N>`, `u<N>`, `i`, `u`) that may not appear literally
    /// in the frozen source table; reuse `T`'s own source reference.
    fn scope_scalar_reference(&self, scalar: ScalarType) -> Option<TypeReferenceHandle> {
        let (binder, _) = self.scope.iter().find(|(_, bound)| {
            matches!(*bound, ValueType::Scalar(bound, Qualification::NONE) if bound == scalar)
        })?;
        self.typed
            .type_reference_table
            .find_named_type_reference(*binder)
    }

    /// A plain open integer is identified by its sign and the declaration of
    /// its width. Translate the machine-local Psi binder through this reading's
    /// const scope before looking up a spelling in the frozen source.
    fn width_parameter_reference(
        &self,
        sign: semantic_vocabulary::IntegerSign,
        parameter: semantic_vocabulary::WidthParameter,
    ) -> Option<TypeReferenceHandle> {
        use crate::source_state::types::TypeReferenceNode;
        let binder = self.const_scope.iter().find(|binding| {
            binding.owner == parameter.owner
                && binding.value == parameter.value
                && binding.scalar_type
                    == ScalarType::Integer(semantic_vocabulary::IntegerType::width_binder())
        })?;
        let table = &self.typed.type_reference_table;
        let references = self.shared.width_parameter_types.get_or_init(|| {
            let mut references = crate::WidthParameterTypes::default();
            for (reference, node) in table.type_reference_rows() {
                if let TypeReferenceNode::Generic {
                    base_symbol,
                    lifetime_arguments,
                    arguments,
                    ..
                } = node
                    && lifetime_arguments.is_empty()
                    && let Some(sign) = self.typed.symbols.integer_family(*base_symbol)
                    && let [width] = table.type_reference_handles(*arguments)
                    && let TypeReferenceNode::Named { symbol, .. } = table.type_reference(*width)
                {
                    references.entry((sign, *symbol)).or_insert(reference);
                }
            }
            references
        });
        references.get(&(sign, binder.symbol)).copied()
    }

    /// A structural operator keeps the exact source operand type, including
    /// its domains. Physical record metadata describes the plain carrier and
    /// cannot stand in for a qualified source during user-operator lookup.
    pub(in crate::read) fn structural_operator_operand_reference(
        &mut self,
        machine: MachineId,
        source: ExpressionHandle,
        operand: ValueType,
    ) -> Checked<Option<TypeReferenceHandle>> {
        let reference = self
            .typed
            .expression_table
            .constructed_value_type_reference(source);
        // Accounted casts already retain their exact post-cast source type.
        // A physical carrier can be shared with the pre-cast qualified type,
        // so its first record source is not the cast's operator operand.
        let reference = if reference.is_valid() {
            reference
        } else if let ExpressionNode::Cast(cast) = self.typed.expression_table.expression(source) {
            cast.result_type
        } else {
            reference
        };
        if !reference.is_valid() {
            return Ok(self.operator_operand_reference(operand));
        }
        let fail = |detail: &str| Refusal {
            source_span: None,
            site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
            reason: RefusalReason::ForeignIdentity,
            detail: detail.into(),
            obligation: None,
        };
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err(fail("a formed operator retains a stale operand type"));
        }
        let declared = self.value_type(machine, reference)?;
        let agrees = if declared.erased() == operand.erased() {
            true
        } else {
            // A borrowed formal and an ordinary implicit reference read name
            // the referent in the body. Normalize that same single layer for
            // correspondence; lookup still receives the full original ref.
            self.reference_referent(machine, declared)?
                .is_some_and(|(referent, _)| referent.erased() == operand.erased())
        };
        let agrees = if agrees {
            true
        } else if let ValueType::Record(record, qualification, _) = operand
            && qualification == declared.qualification()
            && let Some(row) = self.records.get(record)
            && let Some(source) = self.record_sources.get(record)
            && let crate::StorageShape::ByteSequence(carrier) = row.shape
            && crate::read::bytes::byte_record_source_matches(self.typed, machine, row, source)?
        {
            // A mutable formal's carrier omits access because its separate
            // Borrowed row owns that loan. Authenticate that same source-to-
            // carrier correspondence rather than turning it into an owned
            // mutable descriptor. Lookup still receives the full reference.
            crate::read::bytes::byte_view_matches_carrier(
                self.typed,
                machine,
                &self.storage_source_application(reference),
                self.lifetime_owner,
                carrier,
                &row.identity,
            )?
        } else if let ValueType::Record(record, _, _) = operand
            && matches!(
                self.data_type(machine, record)?.shape,
                crate::StorageShape::ElementView { access: None, .. }
            )
        {
            self.view_type_with_formal_access(machine, reference, true)?
                .is_some_and(|formal| formal.erased() == operand.erased())
        } else if let ValueType::Record(record, _, _) = operand
            && self.accessor_array_matches_declared(record, declared)
        {
            true
        } else {
            false
        };
        if !agrees {
            return Err(fail(
                "a formed operator operand differs from its retained declared type",
            ));
        }
        Ok(Some(reference))
    }

    /// Logical and executable range formation use the same actual collection
    /// type and canonical count operands when completing source selection.
    pub(in crate::read) fn complete_collection_range_operator(
        &mut self,
        machine: MachineId,
        owner: SymbolHandle,
        expression: ExpressionHandle,
        collection: Option<TypeReferenceHandle>,
    ) -> Checked<()> {
        let count = self.collection_count_operand_type(machine);
        self.complete_builtin_operator(machine, owner, expression, &[collection, count, count])
    }

    /// Select the source range on its collection before a fixed array is lent
    /// as a whole view and that view is sliced to its requested endpoints.
    pub(in crate::read) fn complete_executable_range(
        &mut self,
        machine: MachineId,
        expression: ExpressionHandle,
        collection: ExpressionHandle,
        base: &Expression,
    ) -> Checked<()> {
        let owner = self.machine_symbol(machine)?;
        let Some(operand @ ValueType::Record(..)) = base.result else {
            return Ok(());
        };
        if let Some(reference) =
            self.structural_operator_operand_reference(machine, collection, operand)?
        {
            self.complete_collection_range_operator(machine, owner, expression, Some(reference))?;
        }
        Ok(())
    }

    /// Publish the operation this reader actually formed. Reads, writable
    /// places and explicit view adapters share the same source association.
    pub(in crate::read) fn complete_formed_operator(
        &mut self,
        machine: MachineId,
        expression: ExpressionHandle,
        value: &Expression,
    ) -> Checked<()> {
        // A materialized constant can be read in a package with no machines.
        // Only a source selection needs operand types and an owning machine.
        if self
            .typed
            .expression_table
            .authored_selection_occurrences(expression)
            .next()
            .is_none()
        {
            return Ok(());
        }
        // Inequality is formed as the negation of its checked equality.
        // The source question still belongs to that binary operation, whose
        // actual operand types are on the equality rather than the outer Not.
        let node = self.typed.expression_table.expression(expression);
        let value = match &value.kind {
            ExpressionKind::Not(equal)
                if matches!(
                    node,
                    ExpressionNode::Binary(binary)
                        if binary.operator == crate::source_state::expression::BinaryOperator::NotEqual
                ) =>
            {
                equal
            }
            // Reading a placed array element wraps the `Index` projection in a
            // generated accessor read call; the indexing operator selection
            // belongs to the inner `Index` operand.
            ExpressionKind::Call {
                callee: crate::body::CallTarget::Boundary { boundary, .. },
                arguments,
                ..
            } if self.is_generated_accessor_boundary(*boundary)
                && matches!(node, ExpressionNode::Indexed(_)) =>
            {
                match arguments.as_slice() {
                    [
                        Expression {
                            kind: ExpressionKind::Borrow { place, .. },
                            ..
                        },
                    ] => place.as_ref(),
                    _ => value,
                }
            }
            _ => value,
        };
        let owner = self.machine_symbol(machine)?;
        match (&value.kind, node) {
            // Range formation already selected on the original collection.
            // Its result can now be a window, a borrow, or a qualified view.
            (_, ExpressionNode::Indexed(indexed))
                if self
                    .typed
                    .expression_table
                    .range_node(indexed.index)
                    .is_some() =>
            {
                Ok(())
            }
            (
                ExpressionKind::Index { base, index, .. }
                | ExpressionKind::ByteElement { base, index, .. },
                ExpressionNode::Indexed(indexed),
            ) => {
                let source = indexed.collection;
                let collection = match base.result {
                    Some(operand) => {
                        self.structural_operator_operand_reference(machine, source, operand)?
                    }
                    None => None,
                };
                // `exact_collection_count` wraps non-`u64` fixed-integer slice
                // and byte indices in an implicit `Cast` to `u64`; authenticate
                // and resolve the operator against the authored index operand.
                let index_operand = match &index.kind {
                    ExpressionKind::Cast(inner)
                        if !matches!(
                            self.typed.expression_table.expression(indexed.index),
                            ExpressionNode::Cast(_)
                        ) =>
                    {
                        inner.result
                    }
                    _ => index.result,
                };
                let index_ref = match index_operand {
                    Some(operand) => {
                        self.structural_operator_operand_reference(machine, indexed.index, operand)?
                    }
                    None => None,
                };
                // An unannotated fixed-array literal has no source type
                // reference of its own; indexing it with an unqualified scalar
                // uses the builtin fixed-array index operation.
                let anonymous_fixed_array = collection.is_none()
                    && matches!(
                        base.result,
                        Some(ValueType::Record(record, crate::body::Qualification::NONE, _))
                            if matches!(
                                self.records.get(record).map(|row| &row.shape),
                                Some(crate::StorageShape::FixedArray { .. })
                            )
                    )
                    && index_operand.is_some_and(|ty| ty.qualification().is_none());
                self.complete_operator(
                    machine,
                    owner,
                    expression,
                    &[collection, index_ref],
                    anonymous_fixed_array,
                )
            }
            (
                ExpressionKind::Strict { left, right, .. }
                | ExpressionKind::ShortCircuit { left, right, .. },
                ExpressionNode::Binary(binary),
            ) => {
                let mut operands = [None; 2];
                for (target, (source, operand)) in operands
                    .iter_mut()
                    .zip([(binary.left, left.result), (binary.right, right.result)])
                {
                    *target = match operand {
                        Some(operand @ ValueType::Record(..)) => {
                            self.structural_operator_operand_reference(machine, source, operand)?
                        }
                        Some(operand) => self.operator_operand_reference(operand),
                        None => None,
                    };
                }
                let intrinsic_bytes_eq = matches!(
                    value.kind,
                    ExpressionKind::Strict {
                        operation: crate::body::Strict::Equal,
                        policy: None,
                        ..
                    }
                ) && matches!(
                    binary.operator,
                    crate::source_state::expression::BinaryOperator::Equal
                        | crate::source_state::expression::BinaryOperator::NotEqual
                ) && self.is_plain_readable_bytes(machine, left.result)?
                    && self.is_plain_readable_bytes(machine, right.result)?;
                if intrinsic_bytes_eq {
                    self.complete_operator(machine, owner, expression, &operands, true)
                } else {
                    self.complete_builtin_operator(machine, owner, expression, &operands)
                }
            }
            _ => {
                // A case test has already resolved its case within the subject's
                // exact sum, so both operands have that retained carrier.
                let operands = match &value.kind {
                    ExpressionKind::Strict { left, right, .. }
                    | ExpressionKind::ShortCircuit { left, right, .. } => {
                        [left.result, right.result]
                    }
                    ExpressionKind::Index { base, index, .. }
                    | ExpressionKind::ByteElement { base, index, .. } => {
                        [base.result, index.result]
                    }
                    ExpressionKind::IsCase { subject, .. } => [subject.result; 2],
                    _ => [None, None],
                }
                .map(|operand| {
                    operand.and_then(|operand| self.operator_operand_reference(operand))
                });
                self.complete_builtin_operator(machine, owner, expression, &operands)
            }
        }
    }

    pub(in crate::read) fn mathematical_operator_operands(
        &self,
    ) -> [Option<TypeReferenceHandle>; 2] {
        let reference = self
            .typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Int)
            .and_then(|symbol| {
                self.typed
                    .type_reference_table
                    .find_named_type_reference(symbol)
            });
        [reference; 2]
    }
    /// The reader has successfully formed a primitive operation. Complete only
    /// its attached source question, retaining any other demanded selection.
    pub(in crate::read) fn complete_builtin_operator(
        &mut self,
        machine: MachineId,
        source_owner: SymbolHandle,
        expression: ExpressionHandle,
        operands: &[Option<TypeReferenceHandle>],
    ) -> Checked<()> {
        self.complete_operator(machine, source_owner, expression, operands, false)
    }

    fn complete_operator(
        &mut self,
        machine: MachineId,
        source_owner: SymbolHandle,
        expression: ExpressionHandle,
        operands: &[Option<TypeReferenceHandle>],
        known_intrinsic: bool,
    ) -> Checked<()> {
        let typed = self.typed;
        let refuse = |detail: String| Refusal {
            source_span: None,
            site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
            reason: RefusalReason::ForeignIdentity,
            detail,
            obligation: None,
        };
        if !typed.expression_table.expression_is_valid(expression) {
            return Err(refuse(format!(
                "completed operator has a stale expression {expression:?}"
            )));
        }
        let node = typed.expression_table.expression(expression);
        let spelling = match node {
            ExpressionNode::Binary(binary) => {
                crate::source_state::operator::binary_operator_spelling(binary.operator)
            }
            ExpressionNode::Unary(unary)
                if unary.operator == crate::source_state::expression::UnaryOperator::BitwiseNot =>
            {
                Some(OperatorSpelling::BitNot)
            }
            ExpressionNode::Unary(_) => None,
            ExpressionNode::Indexed(indexed) => Some(
                if matches!(
                    typed.expression_table.expression(indexed.index),
                    ExpressionNode::Range(_)
                ) {
                    OperatorSpelling::Range
                } else {
                    OperatorSpelling::Index
                },
            ),
            _ => return Ok(()),
        };
        let mut pending = false;
        let mut saw_operator_selection = false;
        for occurrence in typed
            .expression_table
            .authored_selection_occurrences(expression)
        {
            let selection = typed
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| {
                    refuse(format!(
                        "completed operator {expression:?} lost occurrence {occurrence:?}"
                    ))
                })?;
            if selection.kind() != Kind::Operator {
                continue;
            }
            saw_operator_selection = true;
            match selection.target() {
                Target::LateBound(Binding::CheckedOperator) => pending = true,
                Target::Intrinsic(Intrinsic::BuiltinOperator) => {}
                Target::Intrinsic(Intrinsic::CoreIntegerOperator(application)) => {
                    self.validate_core_operator_application(
                        machine,
                        expression,
                        operands,
                        application,
                    )?;
                }
                _ => {
                    return Err(refuse(format!(
                        "primitive operation {expression:?} conflicts with its authored selection {:?}",
                        selection.target(),
                    )));
                }
            }
        }
        if !saw_operator_selection {
            if !known_intrinsic && spelling.is_some() {
                return Err(refuse(format!(
                    "completed operator {expression:?} lost its authored operator selection"
                )));
            }
            return Ok(());
        }
        if !pending {
            return Ok(());
        }
        // Machine contracts name their entry State; source traversal owns the
        // same clause under its uniquely registered machine declaration.
        let owner = operator_owner(typed, source_owner);
        if !owner.is_valid() || !typed.symbols.symbols().nodes().is_valid(owner) {
            return Err(refuse(format!(
                "completed operator {expression:?} has no exact source owner {source_owner:?}"
            )));
        }
        // Suffixed operations have compiler-owned meaning and cannot bind a
        // declaration. Bare operations still check their actual operand types.
        let suffixed = matches!(node, ExpressionNode::Binary(binary)
            if binary.policy != numerics::arithmetic::ArithmeticDomain::Exact);
        if !known_intrinsic && matches!(node, ExpressionNode::Indexed(_)) {
            let Some(spelling) = spelling else {
                return Ok(());
            };
            // A formed collection operation retains its actual source type.
            // Unknown collections and selected user operators stay pending.
            if operands.first().is_none_or(Option::is_none)
                || !crate::source_state::operator::resolve_indexed_spelling_for_operands(
                    typed,
                    spelling,
                    operands,
                    typed.expression_table.source_span(expression),
                )
                .is_empty()
            {
                return Ok(());
            }
            if matches!(spelling, OperatorSpelling::Index | OperatorSpelling::Range)
                && let Some(Some(collection)) = operands.first()
                && operands.iter().flatten().any(|operand| {
                    crate::source_state::operator::operator_operand_is_qualified(typed, *operand)
                        == Some(true)
                })
                && !crate::source_state::operator::has_scoped_operator_meaning(
                    typed, owner, spelling, operands,
                )
            {
                let message = match (spelling, operands) {
                    (OperatorSpelling::Index, [Some(collection), Some(index)]) => format!(
                        "no `[]` declaration accepts collection `{}` and index `{}`; a qualified collection or index requires an exactly matching parameter or an explicit domain cast",
                        typed.display_type_reference_with_constraints(*collection),
                        typed.display_type_reference_with_constraints(*index),
                    ),
                    _ => format!(
                        "no `{}` declaration accepts collection `{}`; a qualified collection requires an exactly matching parameter or an explicit domain cast",
                        if spelling == OperatorSpelling::Range {
                            "[..]"
                        } else {
                            "[]"
                        },
                        typed.display_type_reference_with_constraints(*collection),
                    ),
                };
                return Err(crate::reject(
                    machine,
                    crate::SourceOrigin::of(typed.expression_table.source_span(expression)),
                    message,
                ));
            }
        }
        // The static evaluator supplies exact type-equality receipts; typed
        // byte-range formation retains its already selected builtin meaning.
        // Every other bare operation still resolves its actual operand types.
        if !suffixed
            && !known_intrinsic
            && let Some(spelling) = spelling
        {
            // A specialized generic body can carry a policy-qualified fixed integer
            // (`u<N> in Wrapping`) whose concrete `CoreIntegerOperatorSignature`
            // becomes known only after width specialization.
            let core_integer_policy_builtin = matches!(
                node,
                ExpressionNode::Binary(binary)
                    if binary.policy == numerics::arithmetic::ArithmeticDomain::Exact
                        && matches!(operands, [Some(left), Some(right)] if {
                            use numerics::intrinsics::{CoreIntegerOperand, CoreIntegerOperatorSignature};
                            let read = |reference| {
                                let (_, BuiltinTypeAtom::Integer(carrier), policy) =
                                    crate::source_state::operator::core_integer_operand(typed, reference)?
                                else {
                                    return None;
                                };
                                Some(CoreIntegerOperand { carrier, policy })
                            };
                            binary
                                .operator
                                .scalar_operation()
                                .zip(read(*left).zip(read(*right)))
                                .and_then(|(operation, (left, right))| {
                                    CoreIntegerOperatorSignature::select(operation, [left, right])
                                })
                                .is_some()
                        })
            )
                && !crate::source_state::operator::has_scoped_operator_meaning(
                    typed, owner, spelling, operands,
                );
            if !core_integer_policy_builtin
                && !crate::source_state::operator::has_builtin_spelled_expression_meaning(
                    typed, owner, expression, spelling, operands,
                )
            {
                // A declaration or abstract operator requirement still needs its
                // actual selection. A primitive read cannot answer on its behalf.
                return Ok(());
            }
        }
        self.completed_operators
            .record_builtin(typed, owner, expression)
            .map_err(|error| refuse(error.to_string()))
    }
    /// Check the already selected catalog application against the operands
    /// this reader formed. This never searches for another operator.
    fn validate_core_operator_application(
        &self,
        machine: MachineId,
        expression: ExpressionHandle,
        operands: &[Option<TypeReferenceHandle>],
        selected: numerics::intrinsics::CoreIntegerOperatorSignature,
    ) -> Checked<()> {
        use numerics::intrinsics::{CoreIntegerOperand, CoreIntegerOperatorSignature};
        let mismatch = || {
            identity(
                machine,
                "core operator application differs from its checked operand signature",
            )
        };
        let ExpressionNode::Binary(binary) = self.typed.expression_table.expression(expression)
        else {
            return Err(mismatch());
        };
        let [Some(left), Some(right)] = operands else {
            return Err(mismatch());
        };
        let operand = |reference| {
            let (_, BuiltinTypeAtom::Integer(carrier), policy) =
                crate::source_state::operator::core_integer_operand(self.typed, reference)?
            else {
                return None;
            };
            Some(CoreIntegerOperand { carrier, policy })
        };
        let actual = binary
            .operator
            .scalar_operation()
            .zip(operand(*left).zip(operand(*right)))
            .and_then(|(operation, (left, right))| {
                CoreIntegerOperatorSignature::select(operation, [left, right])
            });
        if selected.is_valid() && actual == Some(selected) {
            Ok(())
        } else {
            Err(mismatch())
        }
    }

    /// Select only a successfully formed pure source operator. The canonical
    /// guarantee remains separate; this is not a semantic-call evaluator.
    pub(in crate::read) fn complete_typed_contract_operator(
        &mut self,
        id: MachineId,
        scope: &crate::read::contracts::ClauseScope<'_>,
        formals: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
        return_type: TypeReferenceHandle,
        expression: ExpressionHandle,
    ) -> Checked<Option<TypeReferenceHandle>> {
        let foreign = |detail| identity(id, detail);
        let typed = self.typed;
        match typed.expression_table.expression(expression) {
            ExpressionNode::Name(path) => {
                let reference = if path.reserved_result_of != symbols::SymbolHandle::invalid() {
                    Some(return_type)
                } else {
                    formals.iter().find_map(|formal| {
                        (path.resolved_symbol() == Some(formal.symbol))
                            .then_some(formal.type_reference)
                    })
                };
                if reference.is_some() {
                    // The ordinary term reader checks the exact result owner,
                    // formal value identity and retained qualification.
                    self.clause_term(id, scope, expression, ClauseUse::Scalar(None))?
                        .scalar(id)?;
                }
                if reference.is_some() {
                    return Ok(reference);
                }
                // A named constant supplies its declared type, not a scalar
                // interpretation of an opaque Format/Meaning value.
                Ok(typed
                    .named_const_declaration(path)
                    .map(|constant| constant.declared_type))
            }
            ExpressionNode::Boolean(_) => {
                Ok(self.operator_operand_reference(ValueType::plain(ScalarType::Boolean)))
            }
            ExpressionNode::Call(call) => {
                let mut arguments = Vec::new();
                for argument in typed.expression_table.expression_handles(call.arguments) {
                    arguments.push(self.complete_typed_contract_operator(
                        id,
                        scope,
                        formals,
                        return_type,
                        *argument,
                    )?);
                }
                // Exact selected catalog headers supply source types only.
                // Other calls still keep their independent selection questions.
                if call.runtime_call.is_some()
                    || call.receiver.is_valid()
                    || !call.machine_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                    || !typed.symbols.symbols().nodes().is_valid(call.target_symbol)
                {
                    return Ok(None);
                }
                let header = typed
                    .bodyless_machine_signature(call.target_symbol)
                    .map_err(foreign)?;
                let Some((owner, header)) = header else {
                    return Ok(None);
                };
                if !matches!(
                    typed.symbols.sealed_intrinsic(owner),
                    Some(language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(_))
                ) {
                    return Ok(None);
                }
                let parameters = crate::read::span(
                    |span| typed.state_parameters.span(span),
                    header.parameters,
                    id,
                    "typed source call parameter span",
                )?;
                if arguments.len() != call.arguments.len() || arguments.len() != parameters.len() {
                    return Err(foreign("typed source call has another argument roster"));
                }
                for (actual, formal) in arguments.iter().zip(parameters) {
                    let Some(actual) = actual else {
                        return Ok(None);
                    };
                    if !typed.type_reference_table.contains_type_reference(*actual)
                        || !typed
                            .type_reference_table
                            .contains_type_reference(formal.type_reference)
                    {
                        return Err(foreign("typed source call has a stale argument type"));
                    }
                    let actual = typed.normalized_type_identity(*actual);
                    let expected = typed.normalized_type_identity(formal.type_reference);
                    if !actual.is_valid() || !expected.is_valid() || actual != expected {
                        return Err(foreign("typed source call changes its argument type"));
                    }
                }
                Ok(Some(header.return_type))
            }
            ExpressionNode::Binary(binary) => {
                let operands = [
                    self.complete_typed_contract_operator(
                        id,
                        scope,
                        formals,
                        return_type,
                        binary.left,
                    )?,
                    self.complete_typed_contract_operator(
                        id,
                        scope,
                        formals,
                        return_type,
                        binary.right,
                    )?,
                ];
                let [Some(left), Some(right)] = operands else {
                    return Err(foreign(
                        "typed contract operator has no exact operand types",
                    ));
                };
                let left = self.result_type(id, left)?;
                let right = self.result_type(id, right)?;
                let pure = match (binary.operator, left, right) {
                    (
                        BinaryOperator::Equal | BinaryOperator::NotEqual,
                        Some(ValueType::Scalar(left, _)),
                        Some(ValueType::Scalar(right, _)),
                    ) => {
                        left == right
                            && matches!(left, ScalarType::Boolean | ScalarType::Integer(_))
                    }
                    (
                        BinaryOperator::And | BinaryOperator::Or,
                        Some(ValueType::Scalar(ScalarType::Boolean, _)),
                        Some(ValueType::Scalar(ScalarType::Boolean, _)),
                    ) => true,
                    _ => false,
                };
                if !pure {
                    return Err(foreign("typed contract has an unformed source operator"));
                }
                self.complete_builtin_operator(id, scope.owner, expression, &operands)?;
                Ok(self.operator_operand_reference(ValueType::plain(ScalarType::Boolean)))
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                let operand = self.complete_typed_contract_operator(
                    id,
                    scope,
                    formals,
                    return_type,
                    unary.operand,
                )?;
                let Some(reference) = operand else {
                    return Err(foreign("typed contract negation has no operand type"));
                };
                if self.scalar_type(id, reference)? != ScalarType::Boolean {
                    return Err(foreign("typed contract negation is not Boolean"));
                }
                self.complete_builtin_operator(id, scope.owner, expression, &[operand])?;
                Ok(operand)
            }
            _ => Ok(None),
        }
    }
}
