/*
The expression family of the reader: names as slots, literals, the scalar
operators and the short-circuit operators, and whether two read expressions
are the same computation. Record literals and member paths are read in
`places`.
*/

mod binary;
mod equivalence;
mod places_and_carriers;
mod read;
#[cfg(test)]
mod tests;

pub(in crate::read) use binary::{binary_expression, binary_selection};
pub(in crate::read) use equivalence::same_computation;

use crate::body::{Expression, ExpressionKind, Qualification, ValueType};
use crate::publication::identity as foreign;
use crate::read::authority::Access;
use crate::read::{Program, Slot, refuse_at, symbol_kind};
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableNamePath};
use crate::{SourceOrigin, Unserved, reject};
use semantic_vocabulary::{MachineId, ScalarTerm, ScalarType, ValueId};
use terminal_check_tables::Checked;

impl<'t> Program<'t> {
    pub(in crate::read) fn authored_node(
        &self,
        id: MachineId,
        node: crate::source_state::SourceNode,
        span: source_text::SourceSpan,
    ) -> Checked<SourceOrigin> {
        let owner = self
            .symbols
            .get(id)
            .copied()
            .filter(|owner| self.typed.symbols.symbols().nodes().is_valid(*owner))
            .ok_or_else(|| foreign(id, "authored occurrence without its source machine"))?;
        Ok(SourceOrigin::AuthoredNode {
            source_member: id,
            owner,
            node,
            span: SourceOrigin::of(span).span(),
        })
    }

    pub(in crate::read) fn slot_of(
        &self,
        id: MachineId,
        slots: &[Slot],
        path: &TableNamePath,
    ) -> Checked<usize> {
        let typed = self.typed;
        if path.reserved_result_of.is_valid() {
            return Err(reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "reserved result outside a contract term",
            ));
        }
        let symbol = path.resolved_symbol().ok_or_else(|| {
            if path.static_application.is_valid() {
                reject(
                    id,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "applied name used as a plain value binding",
                )
            } else {
                foreign(id, "name without a symbol")
            }
        })?;
        if typed.expression_table.name_path_members(path.members).len() != 1 {
            return Err(foreign(id, "projected name path"));
        }
        // ponytail: linear over the body's slots; bodies in the subset hold a
        // handful of locals.
        slots
            .iter()
            .rposition(|slot| slot.symbol == symbol)
            .ok_or_else(|| {
                use symbols::SymbolKind;
                let kind = typed.symbols.get(symbol).kind;
                match kind {
                    SymbolKind::Unknown | SymbolKind::Local | SymbolKind::Parameter => {
                        foreign(id, format!("expression {}", symbol_kind(kind)))
                    }
                    SymbolKind::Root
                    | SymbolKind::Module
                    | SymbolKind::BuiltinType
                    | SymbolKind::Data
                    | SymbolKind::Domain
                    | SymbolKind::Field
                    | SymbolKind::Variant
                    | SymbolKind::CallableContract
                    | SymbolKind::Operator
                    | SymbolKind::Measure
                    | SymbolKind::Proposition
                    | SymbolKind::State
                    | SymbolKind::Trait
                    | SymbolKind::Conformance
                    | SymbolKind::ConformanceParameter
                    | SymbolKind::WireSchema
                    | SymbolKind::PropositionParameter
                    | SymbolKind::PropositionMachineParameter
                    | SymbolKind::Section
                    | SymbolKind::Import
                    | SymbolKind::TypeAlias => reject(
                        id,
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        format!("{} cannot be used as a runtime value", symbol_kind(kind)),
                    ),
                    SymbolKind::TypeParameter
                        if typed.data_type_parameter_by_symbol(symbol).is_some_and(
                            |parameter| {
                                parameter.kind == crate::source_state::data::TypeParameterKind::Type
                            },
                        ) =>
                    {
                        reject(
                            id,
                            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                            "type parameter cannot be used as a runtime value",
                        )
                    }
                    SymbolKind::BuiltinFunction
                    | SymbolKind::Machine
                    | SymbolKind::MathematicalDefinition
                    | SymbolKind::Const
                    | SymbolKind::TypeParameter
                    | SymbolKind::MachineParameter
                    | SymbolKind::HostCapability
                    | SymbolKind::Object
                    | SymbolKind::Function => {
                        refuse_at(id, Unserved::Expression(symbol_kind(kind)))
                    }
                }
            })
    }

    fn enclosing_value_capture(
        &self,
        id: MachineId,
        path: &TableNamePath,
        source: SourceOrigin,
    ) -> Checked<()> {
        use symbols::SymbolKind;
        if path.resolved_symbol().is_some()
            || path.static_application.is_valid()
            || path.reserved_result_of.is_valid()
        {
            return Ok(());
        }
        let [name] = self.typed.expression_table.name_path_members(path.members) else {
            return Ok(());
        };
        let Some(&caller) = self.symbols.get(id) else {
            return Ok(());
        };
        for enclosing in self.typed.enclosing_machines(caller) {
            for state in self.typed.machine_states(enclosing) {
                if [SymbolKind::Parameter, SymbolKind::Local]
                    .into_iter()
                    .any(|kind| {
                        self.typed
                            .symbols
                            .find_child_by_name_and_kind(state.symbol, name.as_str(), kind)
                            .is_some()
                    })
                {
                    return Err(reject(
                        id,
                        source,
                        format!(
                            "nested machine cannot capture enclosing runtime binding `{}` from `{}`; pass it as an argument",
                            name.as_str(),
                            enclosing.name.as_str(),
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// The rejection of a value path `Type::name` whose `Type` is a data
    /// declaration with no member spelled `name`.
    ///
    /// data_and_literals.md: "Case values always use their carrier-qualified
    /// member path", and "Cases, nested data and attached domains share
    /// their owner's member namespace". A path through a data declaration to
    /// a name it has no member of names nothing, in any program.
    pub(super) fn undeclared_data_member(
        &self,
        id: MachineId,
        path: &TableNamePath,
        source: SourceOrigin,
    ) -> Checked<()> {
        let typed = self.typed;
        let (Some(symbol), [_, member]) = (
            path.resolved_symbol(),
            typed.expression_table.name_path_members(path.members),
        ) else {
            return Ok(());
        };
        if typed.symbols.get(symbol).kind != symbols::SymbolKind::Data
            || typed
                .symbols
                .find_child_by_name(symbol, member.as_str())
                .is_some()
        {
            return Ok(());
        }
        Err(reject(
            id,
            source,
            format!(
                "data `{}` has no member `{}`: a case value is written by its \
                 carrier-qualified path, and this path names nothing the type declares",
                typed.symbols.display_path(symbol, "::"),
                member.as_str()
            ),
        ))
    }

    pub(in crate::read) fn node(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
    ) -> Checked<&'t ExpressionNode> {
        let value = self.constant_value(id, expression)?;
        Ok(self.typed.expression_table.expression(value))
    }

    /// The expression a reader interprets in place of `expression`. A use of
    /// an evaluated constant stays a name for its selected declaration, so
    /// every value and contract reader reads the value that declaration
    /// stores (its materialized initializer). Any other expression, a
    /// constant still awaiting a target observation included, reads itself.
    pub(in crate::read) fn constant_value(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
    ) -> Checked<ExpressionHandle> {
        let table = &self.typed.expression_table;
        if !table.expression_is_valid(expression) {
            return Err(foreign(id, "missing expression"));
        }
        if let ExpressionNode::Name(path) = table.expression(expression)
            && let Some(constant) = self.typed.named_const_declaration(path)
            && constant.evaluated_value.is_some()
        {
            if !table.expression_is_valid(constant.materialized_initializer) {
                return Err(foreign(
                    id,
                    "evaluated constant has no materialized initializer",
                ));
            }
            return Ok(constant.materialized_initializer);
        }
        Ok(expression)
    }

    pub(in crate::read) fn erased_aggregate(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        expected: ValueType,
    ) -> Checked<Expression> {
        match self.node(id, handle)? {
            ExpressionNode::Name(path) => {
                let position = self.slot_of(id, slots, path)?;
                let slot = &slots[position];
                if !slot.erased || slot.borrowed.is_some() || slot.value_type != expected {
                    return Err(reject(
                        id,
                        SourceOrigin::of(self.typed.expression_table.source_span(handle)),
                        "erased argument needs a proof binding of its declared type",
                    ));
                }
                Ok(Expression {
                    kind: ExpressionKind::Slot(position),
                    result: Some(slot.value_type),
                    source: SourceOrigin::of(self.typed.expression_table.source_span(handle)),
                    call_context: None,
                })
            }
            ExpressionNode::MachineValue(_) => Err(reject(
                id,
                SourceOrigin::of(self.typed.expression_table.source_span(handle)),
                "erased runtime machine construction",
            )),
            ExpressionNode::ArrayLiteral(_) | ExpressionNode::StructLiteral(_) => {
                self.expression(id, slots, handle, Some(expected))
            }
            _ => Err(refuse_at(
                id,
                Unserved::Expression("erased aggregate needs a constructor or an erased binding"),
            )),
        }
    }

    /// Reads the term at an erased position: an `[erased]` local's
    /// initializer or the argument for an `[erased]` formal. Literals, scalar
    /// bindings and eligible declaration applications contribute terms
    /// without runtime operations. Partial computations need formation
    /// evidence and cannot be introduced by an erased position.
    pub(in crate::read) fn erased_term(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        expected: Option<ScalarType>,
    ) -> Checked<Expression> {
        let node = self.node(id, handle)?;
        let source = SourceOrigin::of(self.typed.expression_table.source_span(handle));
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let (kind, result, qualification) = match node {
            ExpressionNode::MachineValue(_) => {
                return Err(reject(id, source, "erased runtime machine construction"));
            }
            ExpressionNode::Integer(literal)
                if literal.landing().is_none()
                    && matches!(expected, Some(ScalarType::IeeeFloat(_))) =>
            {
                let Some(ScalarType::IeeeFloat(format)) = expected else {
                    unreachable!("float destination selected this landing");
                };
                let (value, _) = self.anonymous_float(id, handle, format)?;
                (
                    ExpressionKind::Float(value),
                    ScalarType::IeeeFloat(format),
                    Qualification::NONE,
                )
            }
            ExpressionNode::Integer(literal) => {
                Self::require_exact_integer_literal(id, literal)?;
                let (kind, integer) =
                    self.integer_literal_expression(id, literal, expected, source)?;
                (kind, ScalarType::Integer(integer), Qualification::NONE)
            }
            ExpressionNode::Float(literal)
                if literal.landing().is_none()
                    && matches!(expected, Some(ScalarType::Integer(_))) =>
            {
                let landed = self.anonymous_value(
                    id,
                    handle,
                    expected,
                    crate::read::types::AnonymousLanding::Implicit,
                )?;
                let kind = match landed.integer.compact_literal(&landed.value) {
                    Some(value) => ExpressionKind::Integer(value),
                    None => ExpressionKind::WideInteger(Box::new(landed.value)),
                };
                (
                    kind,
                    ScalarType::Integer(landed.integer),
                    Qualification::NONE,
                )
            }
            ExpressionNode::Float(literal) => {
                let value = self.float_literal(id, literal, expected, source)?;
                (
                    ExpressionKind::Float(value),
                    ScalarType::IeeeFloat(value.format()),
                    Qualification::NONE,
                )
            }
            ExpressionNode::Binary(_)
                if self.wholly_anonymous(handle)
                    && matches!(expected, Some(ScalarType::IeeeFloat(_))) =>
            {
                let Some(ScalarType::IeeeFloat(format)) = expected else {
                    unreachable!("float destination selected this landing");
                };
                let (value, operators) = self.anonymous_float(id, handle, format)?;
                if !operators.is_empty() {
                    let owner = self.machine_symbol(id)?;
                    self.complete_anonymous_operators(id, owner, &operators)?;
                }
                (
                    ExpressionKind::Float(value),
                    ScalarType::IeeeFloat(format),
                    Qualification::NONE,
                )
            }
            ExpressionNode::Binary(_) if self.wholly_anonymous(handle) => {
                let landed = self.anonymous_value(
                    id,
                    handle,
                    expected,
                    crate::read::types::AnonymousLanding::Implicit,
                )?;
                if !landed.operators.is_empty() {
                    let owner = self.machine_symbol(id)?;
                    self.complete_anonymous_operators(id, owner, &landed.operators)?;
                }
                let kind = match landed.integer.compact_literal(&landed.value) {
                    Some(value) => ExpressionKind::Integer(value),
                    None => ExpressionKind::WideInteger(Box::new(landed.value)),
                };
                (
                    kind,
                    ScalarType::Integer(landed.integer),
                    Qualification::NONE,
                )
            }
            ExpressionNode::Boolean(value) => (
                ExpressionKind::Boolean(*value),
                ScalarType::Boolean,
                Qualification::NONE,
            ),
            ExpressionNode::Name(path) => {
                self.enclosing_value_capture(id, path, source)?;
                self.undeclared_data_member(id, path, source)?;
                let slot = self.slot_of(id, slots, path)?;
                let bound = &slots[slot];
                match bound.value_type {
                    ValueType::Scalar(scalar_type, qualification)
                        if !bound.homed && bound.borrowed.is_none() =>
                    {
                        (ExpressionKind::Slot(slot), scalar_type, qualification)
                    }
                    ValueType::Scalar(..) => {
                        return unserved("erased term that reads storage");
                    }
                    ValueType::Record(_, _, _) | ValueType::Rigid(_) => {
                        return unserved("erased term of a data type");
                    }
                }
            }
            ExpressionNode::Call(_) if let Some(scalar) = expected => {
                use crate::read::clause_terms::ClauseUse;
                use crate::read::contracts::{ClauseScope, ResultTerm};

                let values = slots
                    .iter()
                    .enumerate()
                    .map(|(index, slot)| {
                        if slot.homed
                            || slot.borrowed.is_some()
                            || !matches!(slot.value_type, ValueType::Scalar(..))
                        {
                            None
                        } else {
                            ValueId::new(index as u64 + 1)
                        }
                    })
                    .collect::<Vec<_>>();
                let scope = ClauseScope {
                    slots,
                    values: &values,
                    bound: &[],
                    owner: self.lifetime_owner,
                    result: ResultTerm::Absent("result in an erased term"),
                    subject: None,
                    formal_fields: false,
                    logical: None,
                };
                let (operands, discarded) = self.with_clause_arguments(id, |program| {
                    let mut operands = Vec::new();
                    program
                        .clause_term(
                            id,
                            &scope,
                            handle,
                            ClauseUse::Operand(ValueType::plain(scalar), &mut operands),
                        )?
                        .operand(id)?;
                    Ok(operands)
                })?;
                if !discarded.is_empty() {
                    return Err(reject(
                        id,
                        source,
                        "an erased application discards an operand that needs formation",
                    ));
                }
                let term = crate::body::scalar_clause_value(operands);
                if let Some(term) = &term {
                    let mut pending = vec![term];
                    while let Some(operand) = pending.pop() {
                        match operand {
                            ScalarTerm::DeclarationApplication { arguments, .. } => {
                                pending.extend(arguments)
                            }
                            ScalarTerm::Value { .. }
                            | ScalarTerm::Boolean(_)
                            | semantic_vocabulary::scalar_integer_literal!()
                            | ScalarTerm::IeeeFloatLiteral(_) => {}
                            _ => {
                                return Err(reject(
                                    id,
                                    source,
                                    "an erased application operand needs runtime formation",
                                ));
                            }
                        }
                    }
                }
                let kind = match term {
                    Some(term @ ScalarTerm::DeclarationApplication { .. }) => {
                        ExpressionKind::ErasedApplication(term)
                    }
                    Some(ScalarTerm::Value { id, .. }) => {
                        ExpressionKind::Slot(id.get() as usize - 1)
                    }
                    Some(ScalarTerm::Integer { value, .. }) => ExpressionKind::Integer(value),
                    Some(ScalarTerm::WideInteger { ref value, .. }) => {
                        ExpressionKind::WideInteger(value.clone())
                    }
                    Some(ScalarTerm::IeeeFloatLiteral(value)) => ExpressionKind::Float(value),
                    Some(ScalarTerm::Boolean(value)) => ExpressionKind::Boolean(value),
                    _ => return unserved("erased call without a denotational term"),
                };
                (kind, scalar, Qualification::NONE)
            }
            // Evidence held in an erased field of data (`measured.evidence`)
            // is passed as the witness an erased local of evidence is
            // (`families::evidence_witness`); that the receiving formal
            // takes evidence, and at this index, is checked where the
            // mathematical signature reads evidence (`families`).
            ExpressionNode::Member(member) if expected == Some(ScalarType::Boolean) => {
                let base = self.place(
                    id,
                    slots,
                    member.receiver,
                    None,
                    crate::read::authority::Access::Read,
                )?;
                let evidence =
                    match self.opened_place(id, &base, crate::read::authority::Access::Read)? {
                        Some(record) => self
                            .erased_member(id, record.record(), member.selection.field_symbol())?
                            .and_then(|position| {
                                self.data_type(id, record.record())
                                    .ok()
                                    .and_then(|data| data.erased.get(position))
                                    .map(|erased| erased.evidence)
                            })
                            .unwrap_or(false),
                        None => false,
                    };
                if !evidence {
                    return unserved("erased term other than a literal or a binding");
                }
                (
                    ExpressionKind::Boolean(true),
                    ScalarType::Boolean,
                    Qualification::NONE,
                )
            }
            ExpressionNode::ZeroValue(type_reference) => {
                if !self.typed.contains_type_reference(*type_reference) {
                    return Err(foreign(id, "zero value without a type reference"));
                }
                let value_type = self.local_type(id, *type_reference)?;
                let ValueType::Scalar(scalar, qualification) = value_type else {
                    return unserved("erased term of a data type");
                };
                if !qualification.is_none() {
                    return Err(reject(
                        id,
                        source,
                        "erased zero value cannot establish a qualified scalar domain",
                    ));
                }
                self.zero_established(id, value_type, None, source)?;
                let kind = match scalar {
                    ScalarType::Boolean => ExpressionKind::Boolean(false),
                    ScalarType::Integer(integer) => match integer.sign() {
                        semantic_vocabulary::IntegerSign::Signed => {
                            ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Signed(0))
                        }
                        semantic_vocabulary::IntegerSign::Unsigned => {
                            ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(0))
                        }
                    },
                    ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => {
                        ExpressionKind::Float(semantic_vocabulary::IeeeFloatValue::Binary32(0))
                    }
                    ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => {
                        ExpressionKind::Float(semantic_vocabulary::IeeeFloatValue::Binary64(0))
                    }
                    ScalarType::Callable(_) => {
                        return Err(reject(id, source, "callable type has no zero value"));
                    }
                };
                (kind, scalar, Qualification::NONE)
            }
            _ => return unserved("erased term other than a literal or a binding"),
        };
        Ok(Expression {
            call_context: None,
            kind,
            result: Some(ValueType::Scalar(result, qualification)),
            source,
        })
    }

    /// An inferred binding keeps the complete value its initializer supplies.
    /// Place projections already carry their actual substituted regions; an
    /// earlier inferred type occurrence is not an annotation in this scope.
    /// Context-dependent forms still use their inferred carrier, so literals
    /// land as before and explicit borrows keep their normal formation checks.
    pub(in crate::read) fn inferred_initializer(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        inferred: crate::source_state::types::TypeReferenceHandle,
        mutable_destination: bool,
    ) -> Checked<Expression> {
        let source = SourceOrigin::of(self.typed.expression_table.source_span(handle));
        let node = self.node(id, handle)?;
        if let ExpressionNode::Member(member) = node {
            let value = self.member(id, slots, handle, member, source, Access::Read)?;
            return self.maybe_read_access_leaf(id, value);
        }
        let expected = match node {
            // A constant supplies its declared carrier through the ordinary
            // value reader. Only a local slot needs its storage or borrow type.
            ExpressionNode::Name(path) if self.typed.named_const_declaration(path).is_some() => {
                false
            }
            ExpressionNode::Name(path) => {
                let slot = self.slot_of(id, slots, path)?;
                if slots[slot].borrowed.is_none() {
                    return self.expression(id, slots, handle, Some(slots[slot].value_type));
                }
                true
            }
            ExpressionNode::Match(_)
                if inferred.is_valid()
                    && matches!(
                        self.typed.type_reference_table.type_reference(inferred),
                        crate::source_state::types::TypeReferenceNode::Reference { .. }
                    ) =>
            {
                true
            }
            ExpressionNode::Integer(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::Binary(_) => true,
            _ => false,
        };
        let expected = if expected
            && inferred.is_valid()
            && !matches!(
                self.typed.type_reference_table.type_reference(inferred),
                crate::source_state::types::TypeReferenceNode::Unit
            ) {
            Some(self.local_type(id, inferred)?)
        } else {
            None
        };
        self.initializer(id, slots, handle, expected, mutable_destination)
    }

    /// Reads one expression with its complete contextual type. A literal
    /// needs that context for its integer carrier or its array element and
    /// extent; the caller still checks the resulting type exactly.
    pub(in crate::read) fn expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        expected: Option<ValueType>,
    ) -> Checked<Expression> {
        self.initializer(id, slots, handle, expected, false)
    }

    /// Only a literal at the destination itself can leave establishment to later writes.
    /// Its authored operands re-enter the ordinary expression reader.
    pub(in crate::read) fn initializer(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        expected: Option<ValueType>,
        mutable_destination: bool,
    ) -> Checked<Expression> {
        let mut questions = Vec::new();
        for test in self.typed.expression_table.executable_domain_tests(handle) {
            if let Some(question) = self.require_membership_carrier(id, slots, *test)? {
                questions.push(question);
            }
        }
        let value = self.read_expression(id, slots, handle, expected, mutable_destination)?;
        self.complete_formed_operator(id, handle, &value)?;
        Ok(value.with_membership_tests(questions.into_iter()))
    }
}
