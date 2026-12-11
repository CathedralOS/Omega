//! Static type-equation and type-truth evaluation under rigid-binder scopes.

use semantic_vocabulary::{MachineId, ScalarType};
use symbols::BuiltinTypeAtom;

use super::{Reading, StaticOperatorRead, TypeTruth};
use crate::body::{Qualification, ValueType};
use crate::read::Program;
use crate::read::carriers::{Bound, Scope, Written};
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

impl Program<'_> {
    /// Compare closed scalar and record types by their retained identities.
    /// A record application must retain its complete tuple and exact source
    /// members, including indices unused by its layout. The scope fixes a
    /// type parameter when reading a finite alternative or an applied call.
    /// The body may use its formed structural definitions; other unresolved
    /// parameters, qualifications and unsupported premises stay open.
    /// generics.md,
    /// "Static type equality": "`==` between type expressions states exact
    /// normalized type equality".
    pub(in crate::read) fn closed_type_equation(
        &self,
        scope: Scope<'_>,
        left: TypeReferenceHandle,
        right: TypeReferenceHandle,
    ) -> Option<bool> {
        if !self.typed.contains_type_reference(left) || !self.typed.contains_type_reference(right) {
            return None;
        }
        if matches!(scope, Scope::Own)
            && !self.scope.is_empty()
            && let Some(machine) = self.typed.machine_by_symbol(self.lifetime_owner)
        {
            // Only the generic body's own, already formed structural
            // definitions can introduce this equality. An applied signature
            // keeps its actual binder and must check the original requirement.
            for (parameter, definition) in [(left, right), (right, left)] {
                let TypeReferenceNode::Named { symbol, .. } =
                    self.typed.type_reference_table.type_reference(parameter)
                else {
                    continue;
                };
                if !self.scope.iter().any(|(binder, _)| binder == symbol) {
                    continue;
                }
                for equation in self
                    .typed
                    .declared_type_equations
                    .span_or_empty(machine.declared_type_equations)
                {
                    if !matches!(self.typed.type_reference_table.type_reference(equation.parameter),
                        TypeReferenceNode::Named { symbol: binder, .. } if binder == symbol)
                    {
                        continue;
                    }
                    let expected = self.source_scope.type_identity_in_region_scope(
                        self.typed,
                        equation.definition,
                        self.lifetime_owner,
                    );
                    let actual = self.source_scope.type_identity_in_region_scope(
                        self.typed,
                        definition,
                        self.lifetime_owner,
                    );
                    let supplied = self.source_scope.type_identity_in_region_scope(
                        self.typed,
                        parameter,
                        self.lifetime_owner,
                    );
                    if let (Some(expected), Some(actual), Some(supplied)) =
                        (expected, actual, supplied)
                        && expected.is_valid()
                        && expected == actual
                        && supplied == expected
                    {
                        return Some(true);
                    }
                }
            }
        }
        if let Some((position, excluded)) = self
            .alternative
            .as_ref()
            .and_then(|world| world.remainder.as_ref())
        {
            let rigid = |reference| match self.resolve_written(scope, Written::Reference(reference))
            {
                Bound::Value(value) => self
                    .logical_parameter(value)
                    .is_some_and(|parameter| parameter.0 as usize == *position),
                _ => false,
            };
            let other = match (rigid(left), rigid(right)) {
                (true, false) => Some(right),
                (false, true) => Some(left),
                _ => None,
            };
            if let Some(other) = other
                && excluded
                    .iter()
                    .any(|known| self.closed_type_equation(scope, other, *known) == Some(true))
            {
                return Some(false);
            }
        }
        enum Closed {
            Atom(BuiltinTypeAtom),
            Scalar(ScalarType),
            Record(symbols::SymbolHandle, Option<TypeReferenceHandle>),
        }
        let record = |reference: TypeReferenceHandle| {
            let data = self.typed.closed_data_definition(reference)?;
            // The same source application check that admits record storage
            // checks its complete tuple and substituted members here. A type
            // equation cannot hide an unserved generic premise.
            if !data.requires_facts.is_empty() || !data.lifetime_parameters.is_empty() {
                return None;
            }
            crate::read::source_records::source_application(
                self.typed,
                data,
                reference,
                MachineId::new(1)?,
            )
            .ok()?;
            let declaration = match data.generic_instance {
                Some(origin) => match self.typed.type_reference_table.type_reference(origin) {
                    TypeReferenceNode::Generic { base_symbol, .. } => *base_symbol,
                    _ => return None,
                },
                None => data.symbol,
            };
            Some(Closed::Record(
                declaration,
                data.generic_instance.map(|_| reference),
            ))
        };
        // Qualifications need their own equality rules; retain the existing
        // refusal rather than comparing only their underlying storage.
        let closed = |handle: TypeReferenceHandle, scope: Scope<'_>| {
            if !handle.is_valid()
                || !self
                    .typed
                    .type_reference_table
                    .contains_type_reference(handle)
                || !matches!(
                    self.typed.type_reference_table.type_reference(handle),
                    TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. }
                )
            {
                return None;
            }
            match self.resolve_written(scope, Written::Reference(handle)) {
                Bound::Value(ValueType::Scalar(scalar_type, Qualification::NONE)) => {
                    Some(Closed::Scalar(scalar_type))
                }
                Bound::Value(ValueType::Record(
                    record_id,
                    Qualification::NONE,
                    crate::body::Regions::NONE,
                )) => {
                    let source = self.record_sources.get(record_id)?;
                    if let Some(application) = &source.application {
                        record(application.reference)
                    } else {
                        Some(Closed::Record(source.declaration, None))
                    }
                }
                Bound::Written(Written::Symbol(symbol)) if symbol.is_valid() => self
                    .typed
                    .symbols
                    .builtin_type_atom(symbol)
                    .map(Closed::Atom)
                    .or_else(|| {
                        (self
                            .typed
                            .type_reference_table
                            .type_reference(handle)
                            .as_named_symbol()
                            == Some(symbol))
                        .then(|| record(handle))
                        .flatten()
                    }),
                Bound::Written(Written::Reference(reference)) => {
                    if matches!(scope, Scope::Own)
                        && let TypeReferenceNode::Generic { base_symbol, .. } =
                            self.typed.type_reference_table.type_reference(reference)
                        && self.typed.symbols.integer_family(*base_symbol).is_some()
                    {
                        return self
                            .scalar_type(MachineId::new(1)?, reference)
                            .ok()
                            .map(Closed::Scalar);
                    }
                    record(reference)
                }
                Bound::Value(_) | Bound::Written(_) | Bound::Facts(_) => None,
            }
        };
        // The identity only names a refusal, which is discarded here.
        let scalar = |atom: BuiltinTypeAtom| {
            MachineId::new(1).and_then(|machine| self.atom_type(atom, machine).ok())
        };
        let equal_scalars = |left: ScalarType, right: ScalarType| {
            if left == right {
                return Some(true);
            }
            if let (ScalarType::Integer(left), ScalarType::Integer(right)) = (left, right)
                && left.sign() == right.sign()
                && left.carrier() == right.carrier()
                && [left, right].iter().any(|integer| {
                    matches!(
                        integer.width(),
                        Some(semantic_vocabulary::IntegerWidth::Parameter(_))
                    )
                })
            {
                // Distinct width parameters may acquire the same concrete index.
                return None;
            }
            Some(false)
        };
        Some(match (closed(left, scope)?, closed(right, scope)?) {
            (Closed::Atom(left), Closed::Atom(right)) => left == right,
            (Closed::Scalar(left), Closed::Scalar(right)) => equal_scalars(left, right)?,
            (Closed::Scalar(fixed), Closed::Atom(atom))
            | (Closed::Atom(atom), Closed::Scalar(fixed)) => equal_scalars(scalar(atom)?, fixed)?,
            (Closed::Record(left, left_application), Closed::Record(right, right_application)) => {
                left == right
                    && match (left_application, right_application) {
                        (None, None) => true,
                        (Some(left), Some(right)) => {
                            self.typed.normalized_type_identity(left)
                                == self.typed.normalized_type_identity(right)
                        }
                        _ => false,
                    }
            }
            (Closed::Record(..), _) | (_, Closed::Record(..)) => false,
        })
    }

    /// Whether closed type equations make `expression` false read left to
    /// right: it is decided false, or it is a conjunction one of whose
    /// conjuncts is. generics.md, "Static type equality": "A type equation
    /// in a contract guards what follows it, as a case test does ...
    /// Conjuncts are read left to right; a disjunct whose type equation is
    /// false for the instantiation holds vacuously." So in the machine for
    /// `u16`, the disjunct `T == u8 && result == 7u8` contributes nothing,
    /// and `result == 7u8`, which is not well-typed there, is never read.
    pub(in crate::read) fn guarded_false(&self, expression: ExpressionHandle) -> bool {
        use crate::source_state::expression::BinaryOperator;
        if self.clause_truth(expression) == Some(TypeTruth::Known(false)) {
            return true;
        }
        if !expression.is_valid() {
            return false;
        }
        match self.typed.expression_table.expression(expression) {
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And => {
                self.guarded_false(binary.left) || self.guarded_false(binary.right)
            }
            _ => false,
        }
    }

    /// The truth of an expression static type propositions decide
    /// (`type_truth`). `None` when it is no such proposition, and when the
    /// premises of a rigid type parameter leave it open.
    pub(in crate::read) fn static_truth(&self, expression: ExpressionHandle) -> Option<bool> {
        match self.type_truth(Scope::Own, expression, Reading::Value)? {
            TypeTruth::Known(truth) => Some(truth),
            TypeTruth::Open => None,
        }
    }

    /// The truth of a contract clause of the machine being read, as static
    /// type propositions decide it (`type_truth`, `Reading::Clause`).
    pub(in crate::read) fn clause_truth(&self, expression: ExpressionHandle) -> Option<TypeTruth> {
        self.type_truth(Scope::Own, expression, Reading::Clause)
    }

    /// The truth of a static type proposition: an equation between two
    /// closed builtin types, a field of the integer carrier query
    /// (`carriers`), a call whose contract states its result as such a
    /// proposition (`contract_value`), a local bound to one, and `==`, `&&`,
    /// `||` and `!` over those, where `==` may also compare one with a
    /// Boolean literal. A call counts only in a clause (`Reading`).
    /// `TypeTruth::Open` when the premises of a rigid type parameter do not
    /// decide it. `None` for every other expression, a lone Boolean literal
    /// included except in a callee's stated result: only a type proposition
    /// makes a condition static. generics.md, "Static type equality": "a branch with
    /// established `T == u32` may use that equality to check its operations
    /// and values as u32", so in a machine generated for `u32` the branch
    /// `u32 == u64` is one no value reaches and no rule types.
    pub(in crate::read) fn type_truth(
        &self,
        scope: Scope<'_>,
        expression: ExpressionHandle,
        reading: Reading,
    ) -> Option<TypeTruth> {
        self.observed_type_truth(scope, expression, reading, &mut |_| {})
    }

    pub(in crate::read) fn type_truth_operators(
        &self,
        expression: ExpressionHandle,
        reading: Reading,
    ) -> (Option<TypeTruth>, Vec<StaticOperatorRead>) {
        let mut operators = Vec::new();
        let truth = self.observed_type_truth(Scope::Own, expression, reading, &mut |operator| {
            operators.push(operator);
        });
        (truth, operators)
    }

    fn observed_type_truth(
        &self,
        scope: Scope<'_>,
        expression: ExpressionHandle,
        reading: Reading,
        observe: &mut impl FnMut(StaticOperatorRead),
    ) -> Option<TypeTruth> {
        let truth = self.evaluate_type_truth(scope, expression, reading, observe);
        if matches!(scope, Scope::Own) && matches!(truth, Some(TypeTruth::Known(_))) {
            let table = &self.typed.expression_table;
            let type_equation = match table.expression(expression) {
                ExpressionNode::Binary(binary) => {
                    binary.operator == crate::source_state::expression::BinaryOperator::Equal
                        && matches!(
                            table.expression(binary.left),
                            ExpressionNode::TypeExpression(_)
                        )
                        && matches!(
                            table.expression(binary.right),
                            ExpressionNode::TypeExpression(_)
                        )
                }
                ExpressionNode::Unary(_) => false,
                _ => return truth,
            };
            observe(StaticOperatorRead {
                expression,
                type_equation,
            });
        }
        truth
    }

    fn evaluate_type_truth(
        &self,
        scope: Scope<'_>,
        expression: ExpressionHandle,
        reading: Reading,
        observe: &mut impl FnMut(StaticOperatorRead),
    ) -> Option<TypeTruth> {
        use crate::source_state::expression::{BinaryOperator, UnaryOperator};
        if !expression.is_valid() {
            return None;
        }
        let table = &self.typed.expression_table;
        match table.expression(expression) {
            ExpressionNode::Boolean(value) if reading == Reading::Stated => {
                Some(TypeTruth::Known(*value))
            }
            ExpressionNode::Name(path) if matches!(scope, Scope::Own) => {
                if self.static_truths.is_empty() {
                    return None;
                }
                let resolved = path.resolved_symbol()?;
                if table.name_path_members(path.members).len() != 1 {
                    return None;
                }
                self.static_truths
                    .iter()
                    .rev()
                    .find(|(symbol, _)| *symbol == resolved)
                    .map(|(_, truth)| TypeTruth::Known(*truth))
            }
            ExpressionNode::Member(_) => {
                self.carrier_member(scope, expression)
                    .map(|truth| match truth {
                        Some(truth) => TypeTruth::Known(truth),
                        None => TypeTruth::Open,
                    })
            }
            // Only a sealed query with a policy fixed for this deployment is
            // static. A runtime query still needs an executable observation.
            ExpressionNode::Call(call)
                if reading == Reading::Value && matches!(scope, Scope::Own) =>
            {
                use language_core::sealed_intrinsics::{CompilerPrimitive, SealedIntrinsic};
                let target = self
                    .entered_machine(call.target_symbol)
                    .unwrap_or(call.target_symbol);
                let SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuSupports(
                    architecture,
                )) = self.typed.sealed_callable(target)?
                else {
                    return None;
                };
                let feature = self
                    .read_cpu_feature(
                        MachineId::new(1)?,
                        target,
                        architecture,
                        table.expression_handles(call.arguments),
                        crate::SourceOrigin::of(table.source_span(expression)),
                    )
                    .ok()?;
                self.shared
                    .folded_cpu_support(feature)
                    .map(TypeTruth::Known)
            }
            ExpressionNode::Call(call) if reading != Reading::Value => {
                let (bindings, value) = self.contract_value(scope, call)?;
                self.observed_type_truth(Scope::Callee(&bindings), value, Reading::Stated, observe)
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => Some(
                match self.observed_type_truth(scope, unary.operand, reading, observe)? {
                    TypeTruth::Known(truth) => TypeTruth::Known(!truth),
                    TypeTruth::Open => TypeTruth::Open,
                },
            ),
            ExpressionNode::Binary(binary) => {
                let literal = |handle: ExpressionHandle| match handle
                    .is_valid()
                    .then(|| table.expression(handle))
                {
                    Some(ExpressionNode::Boolean(value)) => Some(*value),
                    _ => None,
                };
                let compare = |truth: TypeTruth, value: bool| match truth {
                    TypeTruth::Known(truth) => TypeTruth::Known(truth == value),
                    TypeTruth::Open => TypeTruth::Open,
                };
                match binary.operator {
                    BinaryOperator::Equal => {
                        if let (
                            Some(ExpressionNode::TypeExpression(left)),
                            Some(ExpressionNode::TypeExpression(right)),
                        ) = (
                            binary
                                .left
                                .is_valid()
                                .then(|| table.expression(binary.left)),
                            binary
                                .right
                                .is_valid()
                                .then(|| table.expression(binary.right)),
                        ) {
                            return self
                                .closed_type_equation(scope, *left, *right)
                                .map(TypeTruth::Known);
                        }
                        match (
                            self.observed_type_truth(scope, binary.left, reading, observe),
                            self.observed_type_truth(scope, binary.right, reading, observe),
                        ) {
                            (Some(TypeTruth::Known(left)), Some(right)) => {
                                Some(compare(right, left))
                            }
                            (Some(left), Some(TypeTruth::Known(right))) => {
                                Some(compare(left, right))
                            }
                            (Some(TypeTruth::Open), Some(TypeTruth::Open)) => Some(TypeTruth::Open),
                            (Some(truth), None) => {
                                literal(binary.right).map(|value| compare(truth, value))
                            }
                            (None, Some(truth)) => {
                                literal(binary.left).map(|value| compare(truth, value))
                            }
                            (None, None) => None,
                        }
                    }
                    BinaryOperator::And => {
                        let left =
                            self.observed_type_truth(scope, binary.left, reading, observe)?;
                        let right =
                            self.observed_type_truth(scope, binary.right, reading, observe)?;
                        Some(match (left, right) {
                            (TypeTruth::Known(false), _) | (_, TypeTruth::Known(false)) => {
                                TypeTruth::Known(false)
                            }
                            (TypeTruth::Known(true), TypeTruth::Known(true)) => {
                                TypeTruth::Known(true)
                            }
                            _ => TypeTruth::Open,
                        })
                    }
                    BinaryOperator::Or => {
                        let left =
                            self.observed_type_truth(scope, binary.left, reading, observe)?;
                        let right =
                            self.observed_type_truth(scope, binary.right, reading, observe)?;
                        Some(match (left, right) {
                            (TypeTruth::Known(true), _) | (_, TypeTruth::Known(true)) => {
                                TypeTruth::Known(true)
                            }
                            (TypeTruth::Known(false), TypeTruth::Known(false)) => {
                                TypeTruth::Known(false)
                            }
                            _ => TypeTruth::Open,
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}
