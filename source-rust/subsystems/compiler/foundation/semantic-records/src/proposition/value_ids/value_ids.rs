// Occurrence-order traversal of `ValueId`s, `ScalarTerm`s, and
// `IntegerMathTerm`s across propositions and scalar expressions.
//
// Every public query (`visit_value_ids`, `visit_value_ids_bounded`,
// `any_value_id`, `visit_scalar_terms`, `visit_integer_math_terms`, and
// `ScalarTerm::visit_terms`) routes through `walk`. `walk` returns
// `(stopped_early, complete)`, where `complete` drops to `false` whenever the
// walk encounters an opaque predicate (`Atom`, `CpuSupports`,
// `IeeeFloatComparison`, `StructuralCaseMembership`, `ContentConservation`) or
// a structural-place read whose dependencies are not captured by `ValueId`s
// alone.
//
// To avoid heap allocation on ordinary expressions without risking stack
// overflow on deep trees, we recurse on the call stack up to
// `INLINE_WALK_DEPTH` (32 frames) and spill to `walk_iterative` once `depth`
// hits zero. The iterative pass reuses two operand scratch buffers
// (`scalar_operands`, `math_operands`) and streams `Conjunction`/`Disjunction`
// slices via `Pending::Propositions(slice::Iter)` so wide lists never push all
// N children onto the stack at once.

// Scope boundary: this module traverses and remaps `ValueId` occurrences in
// authored order; it does not resolve bindings, check types, or rewrite
// structural `PlaceId`s.

// Provenance: in-place `ValueId` remapping lives in sibling `remap.rs`;
// occurrence-order, budget-accounting, and deep-tree tests live in `tests.rs`.

use super::{IntegerMathTerm, Proposition, ScalarTerm};
use crate::ValueId;

mod remap;

enum Pending<'a> {
    Proposition(&'a Proposition),
    Propositions(std::slice::Iter<'a, Proposition>), // Streams list children one at a time without charging `step()`.
    Scalar(&'a ScalarTerm),
    IntegerMath(&'a IntegerMathTerm),
}

impl Proposition {
    pub fn visit_value_ids(&self, mut visit: impl FnMut(ValueId)) -> bool {
        walk(
            Pending::Proposition(self),
            |value| {
                visit(value);
                false
            },
            || true,
            |_| false,
            |_| false,
        )
        .1
    }

    pub fn visit_value_ids_bounded(
        &self,
        remaining: &mut usize,
        mut visit: impl FnMut(ValueId),
    ) -> Option<bool> {
        let mut exhausted = false;
        let result = walk(
            Pending::Proposition(self),
            |value| {
                visit(value);
                false
            },
            || {
                if let Some(rest) = remaining.checked_sub(1) {
                    *remaining = rest;
                    true
                } else {
                    exhausted = true;
                    false
                }
            },
            |_| false,
            |_| false,
        );
        (!exhausted).then_some(result.1)
    }

    pub fn any_value_id(&self, predicate: impl FnMut(ValueId) -> bool) -> bool {
        walk(
            Pending::Proposition(self),
            predicate,
            || true,
            |_| false,
            |_| false,
        )
        .0
    }

    /// Visit every scalar computation, including terms embedded in
    /// mathematical comparisons. A term's operands follow it in authored
    /// occurrence order; no nesting depth silently drops a computation.
    pub fn visit_scalar_terms(&self, mut visit: impl FnMut(&ScalarTerm)) {
        walk(
            Pending::Proposition(self),
            |_| false,
            || true,
            |term| {
                visit(term);
                false
            },
            |_| false,
        );
    }

    /// Visit every mathematical integer term in the proposition in authored
    /// occurrence order.
    pub fn visit_integer_math_terms(&self, mut visit: impl FnMut(&IntegerMathTerm)) {
        walk(
            Pending::Proposition(self),
            |_| false,
            || true,
            |_| false,
            |term| {
                visit(term);
                false
            },
        );
    }
}

impl ScalarTerm {
    /// Visit this computation and its operands using the same traversal
    /// that reads scalar terms inside a proposition.
    pub fn visit_terms(&self, mut visit: impl FnMut(&ScalarTerm)) {
        walk(
            Pending::Scalar(self),
            |_| false,
            || true,
            |term| {
                visit(term);
                false
            },
            |_| false,
        );
    }
}

// Bounds stack recursion before spilling to `walk_iterative`.
const INLINE_WALK_DEPTH: u8 = 32;

#[derive(Clone, Copy, PartialEq, Eq)]
enum WalkOutcome {
    Continue,  // Finished subtree without early stop or budget exhaustion.
    Stopped,   // A visitor predicate returned `true` to short-circuit.
    Exhausted, // The caller's node budget (`step()`) reached zero.
}

fn walk(
    start: Pending<'_>,
    mut visit: impl FnMut(ValueId) -> bool,
    mut step: impl FnMut() -> bool,
    mut scalar: impl FnMut(&ScalarTerm) -> bool,
    mut math: impl FnMut(&IntegerMathTerm) -> bool,
) -> (bool, bool) {
    let mut complete = true;
    let outcome = match start {
        Pending::Proposition(proposition) => walk_prop_bounded(
            proposition,
            INLINE_WALK_DEPTH,
            &mut complete,
            &mut visit,
            &mut step,
            &mut scalar,
            &mut math,
        ),
        Pending::Scalar(term) => walk_scalar_bounded(
            term,
            INLINE_WALK_DEPTH,
            &mut complete,
            &mut visit,
            &mut step,
            &mut scalar,
            &mut math,
        ),
        Pending::IntegerMath(term) => walk_math_bounded(
            term,
            INLINE_WALK_DEPTH,
            &mut complete,
            &mut visit,
            &mut step,
            &mut scalar,
            &mut math,
        ),
        Pending::Propositions(_) => walk_iterative(
            start,
            &mut complete,
            &mut visit,
            &mut step,
            &mut scalar,
            &mut math,
        ),
    };
    match outcome {
        WalkOutcome::Continue => (false, complete),
        WalkOutcome::Stopped => (true, complete),
        WalkOutcome::Exhausted => (false, false),
    }
}

fn walk_prop_bounded(
    proposition: &Proposition,
    depth: u8,
    complete: &mut bool,
    visit: &mut impl FnMut(ValueId) -> bool,
    step: &mut impl FnMut() -> bool,
    scalar: &mut impl FnMut(&ScalarTerm) -> bool,
    math: &mut impl FnMut(&IntegerMathTerm) -> bool,
) -> WalkOutcome {
    if depth == 0 {
        return walk_iterative(
            Pending::Proposition(proposition),
            complete,
            visit,
            step,
            scalar,
            math,
        );
    }
    if !step() {
        return WalkOutcome::Exhausted;
    }
    let next_depth = depth - 1;
    match proposition {
        Proposition::Truth | Proposition::Falsehood => WalkOutcome::Continue,
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_) => {
            *complete = false;
            WalkOutcome::Continue
        }
        Proposition::DeclarationIdentity(clause) => {
            for value in &clause.values {
                if matches!(
                    value.operand,
                    crate::ClauseOperand::Input(_)
                        | crate::ClauseOperand::ProjectedInput(_)
                        | crate::ClauseOperand::Formal(_)
                ) {
                    *complete = false;
                }
            }
            for value in &clause.values {
                if let crate::ClauseOperand::ProjectedInput(subject) = &value.operand {
                    for index in subject.indices() {
                        let outcome = walk_scalar_bounded(
                            index, next_depth, complete, visit, step, scalar, math,
                        );
                        if outcome != WalkOutcome::Continue {
                            return outcome;
                        }
                    }
                }
                if let crate::ClauseOperand::Scalar(source) = &value.operand {
                    let outcome = walk_scalar_bounded(
                        source, next_depth, complete, visit, step, scalar, math,
                    );
                    if outcome != WalkOutcome::Continue {
                        return outcome;
                    }
                }
            }
            for source in clause.float_sources() {
                let outcome =
                    walk_scalar_bounded(source, next_depth, complete, visit, step, scalar, math);
                if outcome != WalkOutcome::Continue {
                    return outcome;
                }
            }
            WalkOutcome::Continue
        }
        Proposition::IsMere(inner)
        | Proposition::Squash(inner)
        | Proposition::Boxed(inner)
        | Proposition::Universal { body: inner, .. } => {
            walk_prop_bounded(inner, next_depth, complete, visit, step, scalar, math)
        }
        Proposition::FloatIntegerConversion(clause) => {
            let outcome = walk_scalar_bounded(
                &clause.source,
                next_depth,
                complete,
                visit,
                step,
                scalar,
                math,
            );
            if outcome != WalkOutcome::Continue {
                return outcome;
            }
            walk_scalar_bounded(
                &clause.result,
                next_depth,
                complete,
                visit,
                step,
                scalar,
                math,
            )
        }
        Proposition::IeeeFloatIntegerExact { source, .. }
        | Proposition::IntegerIeeeFloatExact { source, .. } => {
            walk_scalar_bounded(source, next_depth, complete, visit, step, scalar, math)
        }
        crate::scalar_comparison_operands!(left, right)
        | Proposition::PortWritten {
            port: left,
            byte: right,
        }
        | Proposition::ModelSpecificWritten {
            index: left,
            value: right,
        } => {
            let outcome =
                walk_scalar_bounded(left, next_depth, complete, visit, step, scalar, math);
            if outcome != WalkOutcome::Continue {
                return outcome;
            }
            walk_scalar_bounded(right, next_depth, complete, visit, step, scalar, math)
        }
        crate::integer_math_comparison_operands!(left, right) => {
            let outcome = walk_math_bounded(left, next_depth, complete, visit, step, scalar, math);
            if outcome != WalkOutcome::Continue {
                return outcome;
            }
            walk_math_bounded(right, next_depth, complete, visit, step, scalar, math)
        }
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            for part in parts {
                let outcome =
                    walk_prop_bounded(part, next_depth, complete, visit, step, scalar, math);
                if outcome != WalkOutcome::Continue {
                    return outcome;
                }
            }
            WalkOutcome::Continue
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let outcome =
                walk_prop_bounded(premise, next_depth, complete, visit, step, scalar, math);
            if outcome != WalkOutcome::Continue {
                return outcome;
            }
            walk_prop_bounded(conclusion, next_depth, complete, visit, step, scalar, math)
        }
    }
}

fn walk_math_bounded(
    term: &IntegerMathTerm,
    depth: u8,
    complete: &mut bool,
    visit: &mut impl FnMut(ValueId) -> bool,
    step: &mut impl FnMut() -> bool,
    scalar: &mut impl FnMut(&ScalarTerm) -> bool,
    math: &mut impl FnMut(&IntegerMathTerm) -> bool,
) -> WalkOutcome {
    if depth == 0 {
        return walk_iterative(
            Pending::IntegerMath(term),
            complete,
            visit,
            step,
            scalar,
            math,
        );
    }
    if !step() {
        return WalkOutcome::Exhausted;
    }
    if math(term) {
        return WalkOutcome::Stopped;
    }
    let next_depth = depth - 1;
    match term {
        IntegerMathTerm::Embed(inner) => {
            walk_scalar_bounded(inner, next_depth, complete, visit, step, scalar, math)
        }
        IntegerMathTerm::IntegerLiteral(_) => WalkOutcome::Continue,
        IntegerMathTerm::MathValue { value, source_type } => {
            if scalar(&ScalarTerm::value(
                *value,
                crate::ScalarType::Integer(*source_type),
            )) || visit(*value)
            {
                return WalkOutcome::Stopped;
            }
            WalkOutcome::Continue
        }
        IntegerMathTerm::Add(left, right)
        | IntegerMathTerm::Subtract(left, right)
        | IntegerMathTerm::Multiply(left, right)
        | IntegerMathTerm::Quotient(left, right)
        | IntegerMathTerm::Remainder(left, right)
        | IntegerMathTerm::ShiftLeft {
            value: left,
            count: right,
        } => {
            let outcome = walk_math_bounded(left, next_depth, complete, visit, step, scalar, math);
            if outcome != WalkOutcome::Continue {
                return outcome;
            }
            walk_math_bounded(right, next_depth, complete, visit, step, scalar, math)
        }
    }
}

fn walk_scalar_bounded(
    term: &ScalarTerm,
    depth: u8,
    complete: &mut bool,
    visit: &mut impl FnMut(ValueId) -> bool,
    step: &mut impl FnMut() -> bool,
    scalar: &mut impl FnMut(&ScalarTerm) -> bool,
    math: &mut impl FnMut(&IntegerMathTerm) -> bool,
) -> WalkOutcome {
    if depth == 0 {
        return walk_iterative(Pending::Scalar(term), complete, visit, step, scalar, math);
    }
    if !step() {
        return WalkOutcome::Exhausted;
    }
    if scalar(term) {
        return WalkOutcome::Stopped;
    }
    let next_depth = depth - 1;
    match term {
        ScalarTerm::Value { id, .. } => {
            if visit(*id) {
                return WalkOutcome::Stopped;
            }
            WalkOutcome::Continue
        }
        ScalarTerm::StructuralRead { path, .. } => {
            *complete = false;
            for segment in path {
                if let crate::ScalarReadProjection::Index(index) = segment {
                    let outcome =
                        walk_scalar_bounded(index, next_depth, complete, visit, step, scalar, math);
                    if outcome != WalkOutcome::Continue {
                        return outcome;
                    }
                }
            }
            WalkOutcome::Continue
        }
        crate::scalar_term_predicate_quint_pattern!(..) => {
            *complete = false;
            WalkOutcome::Continue
        }
        ScalarTerm::Boolean(_)
        | crate::scalar_integer_literal!()
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Application { .. } => WalkOutcome::Continue,
        ScalarTerm::DeclarationApplication { arguments, .. } => {
            for argument in arguments {
                let outcome =
                    walk_scalar_bounded(argument, next_depth, complete, visit, step, scalar, math);
                if outcome != WalkOutcome::Continue {
                    return outcome;
                }
            }
            WalkOutcome::Continue
        }
        crate::scalar_term_unary_operand!(operand) => {
            walk_scalar_bounded(operand, next_depth, complete, visit, step, scalar, math)
        }
        crate::scalar_term_binary_operands!(left, right) => {
            let outcome =
                walk_scalar_bounded(left, next_depth, complete, visit, step, scalar, math);
            if outcome != WalkOutcome::Continue {
                return outcome;
            }
            walk_scalar_bounded(right, next_depth, complete, visit, step, scalar, math)
        }
    }
}

#[cold]
fn walk_iterative(
    start: Pending<'_>,
    complete: &mut bool,
    visit: &mut impl FnMut(ValueId) -> bool,
    step: &mut impl FnMut() -> bool,
    scalar: &mut impl FnMut(&ScalarTerm) -> bool,
    math: &mut impl FnMut(&IntegerMathTerm) -> bool,
) -> WalkOutcome {
    let mut pending = vec![start];
    // One operand buffer serves the whole walk; the stack pops the
    // operands in declaration order.
    let mut scalar_operands = Vec::new();
    let mut math_operands = Vec::new();
    while let Some(node) = pending.pop() {
        // `Pending::Propositions` is a slice cursor for an already-charged
        // `Conjunction`/`Disjunction` node, so we must not charge `step()` on it.
        if !matches!(node, Pending::Propositions(_)) && !step() {
            return WalkOutcome::Exhausted;
        }
        match node {
            Pending::Propositions(mut parts) => {
                if let Some(part) = parts.next() {
                    pending.push(Pending::Propositions(parts));
                    pending.push(Pending::Proposition(part));
                }
            }
            Pending::Proposition(proposition) => match proposition {
                Proposition::Truth | Proposition::Falsehood => {}
                Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::ContentConservation(_) => *complete = false,
                Proposition::DeclarationIdentity(clause) => {
                    for source in clause.float_sources().rev() {
                        pending.push(Pending::Scalar(source));
                    }
                    for value in clause.values.iter().rev() {
                        match &value.operand {
                            crate::ClauseOperand::Scalar(source) => {
                                pending.push(Pending::Scalar(source))
                            }
                            crate::ClauseOperand::ProjectedInput(subject) => {
                                *complete = false;
                                pending.extend(subject.indices().rev().map(Pending::Scalar));
                            }
                            crate::ClauseOperand::Input(_) | crate::ClauseOperand::Formal(_) => {
                                *complete = false
                            }
                            crate::ClauseOperand::ByteContents(value) => {
                                if matches!(
                                    value,
                                    crate::ByteContentsClauseValue::Observation { .. }
                                ) {
                                    *complete = false;
                                }
                                pending.extend(value.indices().rev().map(Pending::Scalar));
                            }
                            crate::ClauseOperand::Application { .. }
                            | crate::ClauseOperand::MathematicalApplication { .. }
                            | crate::ClauseOperand::Construction { .. }
                            | crate::ClauseOperand::CaseTest { .. }
                            | crate::ClauseOperand::FloatMeaning(_) => {}
                        }
                    }
                }
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner) => pending.push(Pending::Proposition(inner)),
                Proposition::Universal { body, .. } => pending.push(Pending::Proposition(body)),
                Proposition::FloatIntegerConversion(clause) => {
                    pending.push(Pending::Scalar(&clause.result));
                    pending.push(Pending::Scalar(&clause.source));
                }
                Proposition::IeeeFloatIntegerExact { source, .. }
                | Proposition::IntegerIeeeFloatExact { source, .. } => {
                    pending.push(Pending::Scalar(source))
                }
                crate::scalar_comparison_operands!(left, right)
                | Proposition::PortWritten {
                    port: left,
                    byte: right,
                }
                | Proposition::ModelSpecificWritten {
                    index: left,
                    value: right,
                } => {
                    pending.push(Pending::Scalar(right));
                    pending.push(Pending::Scalar(left));
                }
                crate::integer_math_comparison_operands!(left, right) => {
                    pending.push(Pending::IntegerMath(right));
                    pending.push(Pending::IntegerMath(left));
                }
                Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                    pending.push(Pending::Propositions(parts.iter()));
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(Pending::Proposition(conclusion));
                    pending.push(Pending::Proposition(premise));
                }
            },
            Pending::IntegerMath(term) => {
                if math(term) {
                    return WalkOutcome::Stopped;
                }
                match term {
                    IntegerMathTerm::Embed(term) => pending.push(Pending::Scalar(term)),
                    IntegerMathTerm::IntegerLiteral(_) => {}
                    IntegerMathTerm::MathValue { value, source_type } => {
                        if scalar(&ScalarTerm::value(
                            *value,
                            crate::ScalarType::Integer(*source_type),
                        )) || visit(*value)
                        {
                            return WalkOutcome::Stopped;
                        }
                    }
                    term @ (IntegerMathTerm::Add(_, _)
                    | IntegerMathTerm::Subtract(_, _)
                    | IntegerMathTerm::Multiply(_, _)
                    | IntegerMathTerm::Quotient(_, _)
                    | IntegerMathTerm::Remainder(_, _)
                    | IntegerMathTerm::ShiftLeft { .. }) => {
                        term.append_operands(&mut math_operands);
                        pending.extend(math_operands.drain(..).rev().map(Pending::IntegerMath));
                    }
                }
            }
            Pending::Scalar(term) => {
                if scalar(term) {
                    return WalkOutcome::Stopped;
                }
                match term {
                    ScalarTerm::Value { id, .. } => {
                        if visit(*id) {
                            return WalkOutcome::Stopped;
                        }
                    }
                    ScalarTerm::StructuralRead { .. } => {
                        *complete = false;
                        term.append_operands(&mut scalar_operands);
                        pending.extend(scalar_operands.drain(..).rev().map(Pending::Scalar));
                    }
                    crate::scalar_term_predicate_quint_pattern!(..) => *complete = false,
                    ScalarTerm::Boolean(_)
                    | crate::scalar_integer_literal!()
                    | ScalarTerm::IeeeFloatLiteral(_)
                    | ScalarTerm::Application { .. } => {}
                    ScalarTerm::DeclarationApplication { .. }
                    | crate::scalar_term_unary_operand!()
                    | crate::scalar_term_binary_operands!() => {
                        term.append_operands(&mut scalar_operands);
                        pending.extend(scalar_operands.drain(..).rev().map(Pending::Scalar));
                    }
                }
            }
        }
    }
    WalkOutcome::Continue
}

#[cfg(test)]
mod tests;
