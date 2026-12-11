//! Structural expression equality, static-argument equality, display helpers,
//! and literal extraction on `ExpressionTable`.

use super::*;

impl ExpressionTable {
    pub(crate) fn static_arguments_equal_with(
        &self,
        left: &StaticMachineArgument,
        right: &StaticMachineArgument,
        equal_types: &impl Fn(
            crate::source_state::types::TypeReferenceHandle,
            crate::source_state::types::TypeReferenceHandle,
        ) -> bool,
    ) -> bool {
        self.static_arguments_equal_inner(left, right, equal_types, &mut Vec::new())
    }

    fn static_arguments_equal_inner(
        &self,
        left: &StaticMachineArgument,
        right: &StaticMachineArgument,
        equal_types: &impl Fn(
            crate::source_state::types::TypeReferenceHandle,
            crate::source_state::types::TypeReferenceHandle,
        ) -> bool,
        members: &mut Vec<(Handle<StaticMachineArgument>, Handle<StaticMachineArgument>)>,
    ) -> bool {
        if std::ptr::eq(left, right) {
            return true;
        }
        left.symbol == right.symbol
            && left.path == right.path
            && left.const_literal == right.const_literal
            && left.evidence_projection == right.evidence_projection
            && equal_types(left.type_reference, right.type_reference)
            && match (&left.application, &right.application) {
                (None, None) => true,
                (Some(left), Some(right)) => {
                    left.lifetime_arguments == right.lifetime_arguments
                        && left.arguments.len() == right.arguments.len()
                        && left
                            .arguments
                            .iter()
                            .zip(&right.arguments)
                            .all(|(left, right)| {
                                self.static_arguments_equal_inner(left, right, equal_types, members)
                            })
                        && if !left.member.is_valid() && !right.member.is_valid() {
                            true
                        } else if members.contains(&(left.member, right.member)) {
                            false
                        } else if let (Some(left_member), Some(right_member)) = (
                            self.static_member(left.member),
                            self.static_member(right.member),
                        ) {
                            members.push((left.member, right.member));
                            let equal = self.static_arguments_equal_inner(
                                left_member,
                                right_member,
                                equal_types,
                                members,
                            );
                            members.pop();
                            equal
                        } else {
                            false
                        }
                }
                _ => false,
            }
    }

    /// Materializing a constant may append its value and its children.
    /// Every expression already present must still have the same meaning,
    /// including the rows that its handles refer to.
    pub fn retains_input_storage(&self, source: &Self) -> bool {
        fn rows<T: Default + PartialEq>(current: &Arena<T>, source: &Arena<T>) -> bool {
            super::super::retains_input_rows(current, source, |_, current, original| {
                current == original
            })
        }
        if self.constructed_value_type_count < source.constructed_value_type_count
            || self.construction_required_type_count < source.construction_required_type_count
        {
            return false;
        }
        if !super::super::retains_input_rows(
            &self.expressions,
            &source.expressions,
            |handle, current, original| {
                let position = source_span_index(expression_handle(handle));
                let mut expected = original.metadata;
                // A source records attachments through its initialized prefix.
                // Adding one beyond that prefix does not rewrite a source input.
                if position >= source.constructed_value_type_count {
                    expected.constructed_value_type = current.metadata.constructed_value_type;
                }
                if position >= source.construction_required_type_count {
                    expected.construction_required_type =
                        current.metadata.construction_required_type;
                }
                expected == current.metadata && original.node == current.node
            },
        ) {
            return false;
        }
        macro_rules! storage {
            ($($arena:ident),* $(,)?) => {{
                // Exhaustive destructuring makes adding an unaccounted
                // storage family a compile error. Node changes are the
                // explicit exception, authenticated by the materializer.
                let Self {
                    expressions: _,
                    build_selection_inputs: _,
                    constructed_value_type_count: _,
                    construction_required_type_count: _,
                    $($arena: _,)*
                } = self;
                if self.build_selection_inputs.0.get(..source.build_selection_inputs.0.len())
                    != Some(source.build_selection_inputs.0.as_slice())
                {
                    return false;
                }
                $(if !rows(&self.$arena, &source.$arena) { return false; })*
                true
            }};
        }
        storage!(
            build_selection_requests,
            expression_roots,
            constructed_value_types,
            construction_required_types,
            authored_selection_occurrence_ids,
            executable_domain_test_rows,
            resolved_domain_casts,
            expression_handles,
            name_path_members,
            name_path_member_symbols,
            struct_fields,
            match_arms,
            match_patterns,
            match_capture_handles,
            match_fields,
            completed_values,
            match_proof_selectors,
            static_machine_applications,
            static_machine_arguments,
            static_machine_bindings,
            static_machine_lifetime_bindings,
        )
    }

    pub fn expressions_structurally_equal(&self, a: ExpressionHandle, b: ExpressionHandle) -> bool {
        if a == b {
            return true;
        }
        if !a.is_valid()
            || !b.is_valid()
            || self.direct_pattern_component(a) != self.direct_pattern_component(b)
        {
            return false;
        }
        match (self.expression(a), self.expression(b)) {
            (ExpressionNode::Match(x), ExpressionNode::Match(y)) => {
                let x_arms = self.match_arms(x.arms);
                let y_arms = self.match_arms(y.arms);
                x_arms.len() == y_arms.len()
                    && self.match_captures(*x) == self.match_captures(*y)
                    && x_arms.iter().zip(y_arms).all(|(x, y)| {
                        let left = self.match_patterns(x.patterns);
                        let right = self.match_patterns(y.patterns);
                        let patterns_equal = left.len() == right.len()
                            && left.iter().zip(right).all(|(&x, &y)| match (x, y) {
                                (MatchPattern::Value(x), MatchPattern::Value(y)) => {
                                    self.expressions_structurally_equal(x, y)
                                }
                                (MatchPattern::Wildcard, MatchPattern::Wildcard) => true,
                                (
                                    MatchPattern::Destructure(left),
                                    MatchPattern::Destructure(right),
                                ) => left == right,
                                _ => false,
                            });
                        patterns_equal
                            && self.expressions_structurally_equal(x.guard, y.guard)
                            && self.expressions_structurally_equal(x.value, y.value)
                    })
            }
            (ExpressionNode::SavedSubject(left), ExpressionNode::SavedSubject(right)) => {
                if left.component != right.component {
                    return false;
                }
                left.capture == right.capture
                    && self.expressions_structurally_equal(left.pattern_head, right.pattern_head)
            }
            (ExpressionNode::Integer(x), ExpressionNode::Integer(y)) => x == y,
            (ExpressionNode::Boolean(x), ExpressionNode::Boolean(y)) => x == y,
            (ExpressionNode::String(x), ExpressionNode::String(y)) => x == y,
            (ExpressionNode::Float(x), ExpressionNode::Float(y)) => x == y,
            (ExpressionNode::UndeterminedNaN(left), ExpressionNode::UndeterminedNaN(right)) => {
                left == right
            }
            (ExpressionNode::Name(x), ExpressionNode::Name(y)) => {
                x.head_symbol == y.head_symbol
                    && x.symbol == y.symbol
                    && match (
                        self.static_member(x.static_application),
                        self.static_member(y.static_application),
                    ) {
                        (Some(left), Some(right)) => {
                            self.static_arguments_equal_with(left, right, &|left, right| {
                                left == right
                            })
                        }
                        (None, None) => {
                            !x.static_application.is_valid() && !y.static_application.is_valid()
                        }
                        _ => false,
                    }
                    && identifier_texts_equal(
                        self.name_path_members(x.members),
                        self.name_path_members(y.members),
                    )
            }
            (ExpressionNode::Member(x), ExpressionNode::Member(y)) => {
                x.selection == y.selection
                    && x.member.as_str() == y.member.as_str()
                    && self.expressions_structurally_equal(x.receiver, y.receiver)
            }
            (ExpressionNode::Borrow(x), ExpressionNode::Borrow(y)) => {
                x.access == y.access && self.expressions_structurally_equal(x.target, y.target)
            }
            (ExpressionNode::Unary(x), ExpressionNode::Unary(y)) => {
                x.operator == y.operator
                    && self.expressions_structurally_equal(x.operand, y.operand)
            }
            (ExpressionNode::Binary(x), ExpressionNode::Binary(y)) => {
                x.operator == y.operator
                    && x.policy == y.policy
                    && x.policy_operands == y.policy_operands
                    && x.negation == y.negation
                    && self.expressions_structurally_equal(x.left, y.left)
                    && self.expressions_structurally_equal(x.right, y.right)
            }
            (ExpressionNode::Indexed(x), ExpressionNode::Indexed(y)) => {
                self.expressions_structurally_equal(x.collection, y.collection)
                    && self.expressions_structurally_equal(x.index, y.index)
            }
            (ExpressionNode::Range(x), ExpressionNode::Range(y)) => {
                x.end_inclusive == y.end_inclusive
                    && self.optional_expression_structurally_equal(x.start, y.start)
                    && self.optional_expression_structurally_equal(x.end, y.end)
            }
            (ExpressionNode::Call(x), ExpressionNode::Call(y)) => {
                // Descriptor identity and an effect-free signature do not
                // establish a mathematical function or repeatable result.
                x.runtime_call.is_none()
                    && y.runtime_call.is_none()
                    && x.target_symbol == y.target_symbol
                    && x.callback_result_relation == y.callback_result_relation
                    && x.exact_coercion_target == y.exact_coercion_target
                    && x.target.as_str() == y.target.as_str()
                    && self.expressions_structurally_equal(x.receiver, y.receiver)
                    && self.expression_spans_structurally_equal(x.arguments, y.arguments)
            }
            _ => false,
        }
    }

    fn optional_expression_structurally_equal(
        &self,
        a: ExpressionHandle,
        b: ExpressionHandle,
    ) -> bool {
        if a.is_valid() != b.is_valid() {
            return false;
        }
        !a.is_valid() || self.expressions_structurally_equal(a, b)
    }

    fn expression_spans_structurally_equal(
        &self,
        a: HandleSpan<ExpressionHandle>,
        b: HandleSpan<ExpressionHandle>,
    ) -> bool {
        let a = self.expression_handles(a);
        let b = self.expression_handles(b);
        a.len() == b.len()
            && a.iter()
                .zip(b.iter())
                .all(|(x, y)| self.expressions_structurally_equal(*x, *y))
    }

    pub fn expression_count(&self) -> usize {
        self.expressions.len()
    }

    pub fn expression_nodes(&self) -> impl Iterator<Item = &ExpressionNode> {
        self.iter_expressions().map(|(_, node)| node)
    }

    pub fn expression_entries(&self) -> impl Iterator<Item = (ExpressionHandle, &ExpressionNode)> {
        self.iter_expressions()
    }

    pub fn display_name(&self, handle: ExpressionHandle) -> String {
        let mut rendered = String::new();
        self.write_display_name(handle, &mut rendered);
        rendered
    }

    pub fn write_display_name(&self, handle: ExpressionHandle, out: &mut String) {
        self.expression(handle).write_display_name(self, out);
    }

    /// The value of a closed integer calculation, as an array extent
    /// (`[u8; 6 / 2]`) reads it: the exact value under each typed
    /// operand's carrier, or `None`. A calculation with no exact value
    /// (`7 / 2`, `200u8 + 100u8`, a division by zero), one under an
    /// operator suffix (`+%`) and one outside `i64` read as `None`,
    /// never as a truncated or wrapped number.
    pub fn constant_integer_value(&self, mut handle: ExpressionHandle) -> Option<i64> {
        use crate::source_state::const_integer::{ExactInteger, Operators, exact_value};
        loop {
            if !handle.is_valid() {
                return None;
            }
            match self.expression(handle) {
                ExpressionNode::Borrow(inner) => handle = inner.target,
                _ => break,
            }
        }
        match exact_value(self, handle, Operators::WithQuotients, &|_| None) {
            ExactInteger::Value { value, .. } => value.to_i64(),
            ExactInteger::Undecided | ExactInteger::Refused(_) => None,
        }
    }

    pub fn string_literal(&self, handle: ExpressionHandle) -> Option<&[u8]> {
        match self.expression(handle) {
            ExpressionNode::String(value) => Some(value.as_ref()),
            _ => None,
        }
    }
}

pub(super) fn source_span_index(handle: ExpressionHandle) -> usize {
    usize::try_from(handle.arena_index())
        .expect("expression index overflow")
        .checked_sub(1)
        .expect("invalid expression handle has no source span")
}

impl Default for ExpressionTable {
    fn default() -> Self {
        Self::new()
    }
}
