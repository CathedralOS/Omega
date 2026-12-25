// Iterative heap-backed `PartialEq`, `Eq`, `Clone`, and `Drop` for `TargetByteView`, `TargetBooleanExpression`, and `TargetIntegerExpression` so deeply nested trees cannot overflow the call stack.

use super::{TargetBooleanExpression, TargetByteView, TargetIntegerExpression};
use operation_operands::integer_arithmetic::{
    IntegerArithmetic, IntegerShiftDirection, IntegerShiftPolicy,
};
use semantic_vocabulary::{IntegerType, IntegerValue, ObligationId, OperationId, PlaceId, ValueId};
use terminal_psi::StructuralPathSegment;

impl Eq for TargetByteView {}
impl Eq for TargetBooleanExpression {}
impl Eq for TargetIntegerExpression {}

impl PartialEq for TargetByteView {
    fn eq(&self, other: &Self) -> bool {
        trees_equal(EqWork::ByteView(self, other))
    }
}

impl PartialEq for TargetBooleanExpression {
    fn eq(&self, other: &Self) -> bool {
        trees_equal(EqWork::Boolean(self, other))
    }
}

impl PartialEq for TargetIntegerExpression {
    fn eq(&self, other: &Self) -> bool {
        trees_equal(EqWork::Integer(self, other))
    }
}

impl Clone for TargetByteView {
    fn clone(&self) -> Self {
        // :LeafFastPath — leaf variants skip allocating a heap work stack.
        if let Some(leaf) = try_clone_leaf_byte_view(self) {
            return leaf;
        }
        let mut built = CloneBuffers::default();
        run_clone(vec![CloneWork::VisitByteView(self)], &mut built);
        built.byte_views.pop().expect("cloned byte view")
    }
}

impl Clone for TargetBooleanExpression {
    fn clone(&self) -> Self {
        // :LeafFastPath
        if let Some(leaf) = try_clone_leaf_boolean(self) {
            return leaf;
        }
        let mut built = CloneBuffers::default();
        run_clone(vec![CloneWork::VisitBoolean(self)], &mut built);
        built.booleans.pop().expect("cloned boolean expression")
    }
}

impl Clone for TargetIntegerExpression {
    fn clone(&self) -> Self {
        // :LeafFastPath
        if let Some(leaf) = try_clone_leaf_integer(self) {
            return leaf;
        }
        let mut built = CloneBuffers::default();
        run_clone(vec![CloneWork::VisitInteger(self)], &mut built);
        built.integers.pop().expect("cloned integer expression")
    }
}

// Leaf dummies let `push_integer`/`push_boolean` detach owned subtrees with
// `mem::replace` so Rust's automatic field-drop hits a leaf and never recurses.
fn dummy_integer() -> TargetIntegerExpression {
    TargetIntegerExpression::Immediate {
        source_value: ValueId::new(1).expect("nonzero value id"),
        value: IntegerValue::Unsigned(0),
    }
}

fn dummy_boolean() -> TargetBooleanExpression {
    TargetBooleanExpression::Immediate {
        source_value: ValueId::new(1).expect("nonzero value id"),
        value: false,
    }
}

enum DropWork {
    Integer(TargetIntegerExpression),
    Boolean(TargetBooleanExpression),
}

fn is_leaf_byte_view(view: &TargetByteView) -> bool {
    !matches!(view, TargetByteView::Subslice { .. })
}

fn is_leaf_boolean(expr: &TargetBooleanExpression) -> bool {
    !matches!(
        expr,
        TargetBooleanExpression::ElementViewRead { .. }
            | TargetBooleanExpression::Not { .. }
            | TargetBooleanExpression::Equal { .. }
            | TargetBooleanExpression::IntegerEqual { .. }
            | TargetBooleanExpression::IntegerLessThan { .. }
            | TargetBooleanExpression::IntegerLessOrEqual { .. }
    )
}

fn is_leaf_integer(expr: &TargetIntegerExpression) -> bool {
    matches!(
        expr,
        TargetIntegerExpression::BlockParameter(_)
            | TargetIntegerExpression::ScalarHome(_)
            | TargetIntegerExpression::ByteSequenceLength { .. }
            | TargetIntegerExpression::ElementViewLength { .. }
            | TargetIntegerExpression::Immediate { .. }
            | TargetIntegerExpression::Parameter { .. }
            | TargetIntegerExpression::StructuralField { .. }
    )
}

fn push_integer(expr: &mut TargetIntegerExpression, stack: &mut Vec<DropWork>) {
    if !is_leaf_integer(expr) {
        stack.push(DropWork::Integer(std::mem::replace(expr, dummy_integer())));
    }
}

fn push_boolean(expr: &mut TargetBooleanExpression, stack: &mut Vec<DropWork>) {
    if !is_leaf_boolean(expr) {
        stack.push(DropWork::Boolean(std::mem::replace(expr, dummy_boolean())));
    }
}

impl Drop for TargetByteView {
    fn drop(&mut self) {
        // :LeafFastPath
        if is_leaf_byte_view(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_byte_view(self, &mut stack);
        drain_drop_stack(stack);
    }
}

impl Drop for TargetBooleanExpression {
    fn drop(&mut self) {
        // :LeafFastPath
        if is_leaf_boolean(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_boolean(self, &mut stack);
        drain_drop_stack(stack);
    }
}

impl Drop for TargetIntegerExpression {
    fn drop(&mut self) {
        // :LeafFastPath
        if is_leaf_integer(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_integer(self, &mut stack);
        drain_drop_stack(stack);
    }
}

fn drain_drop_stack(mut stack: Vec<DropWork>) {
    while let Some(item) = stack.pop() {
        match item {
            DropWork::Integer(mut expr) => drain_integer(&mut expr, &mut stack),
            DropWork::Boolean(mut expr) => drain_boolean(&mut expr, &mut stack),
        }
    }
}

fn drain_byte_view(view: &mut TargetByteView, stack: &mut Vec<DropWork>) {
    if let TargetByteView::Subslice { start, end, .. } = view {
        push_integer(start, stack);
        push_integer(end, stack);
    }
}

fn drain_boolean(expr: &mut TargetBooleanExpression, stack: &mut Vec<DropWork>) {
    match expr {
        TargetBooleanExpression::BlockParameter(_)
        | TargetBooleanExpression::ScalarHome(_)
        | TargetBooleanExpression::Immediate { .. }
        | TargetBooleanExpression::Parameter { .. }
        | TargetBooleanExpression::StructuralField { .. }
        | TargetBooleanExpression::ByteSequencePredicate { .. }
        | TargetBooleanExpression::ByteSequenceEqual { .. } => {}
        TargetBooleanExpression::ElementViewRead { index, .. } => {
            push_integer(index, stack);
        }
        TargetBooleanExpression::Not { operand, .. } => {
            push_boolean(operand, stack);
        }
        TargetBooleanExpression::Equal { left, right, .. } => {
            push_boolean(left, stack);
            push_boolean(right, stack);
        }
        TargetBooleanExpression::IntegerEqual { left, right, .. }
        | TargetBooleanExpression::IntegerLessThan { left, right, .. }
        | TargetBooleanExpression::IntegerLessOrEqual { left, right, .. } => {
            push_integer(left, stack);
            push_integer(right, stack);
        }
    }
}

fn drain_integer(expr: &mut TargetIntegerExpression, stack: &mut Vec<DropWork>) {
    match expr {
        TargetIntegerExpression::BlockParameter(_)
        | TargetIntegerExpression::ScalarHome(_)
        | TargetIntegerExpression::ByteSequenceLength { .. }
        | TargetIntegerExpression::ElementViewLength { .. }
        | TargetIntegerExpression::Immediate { .. }
        | TargetIntegerExpression::Parameter { .. }
        | TargetIntegerExpression::StructuralField { .. } => {}
        TargetIntegerExpression::ByteSequenceRead { index, .. }
        | TargetIntegerExpression::ElementViewRead { index, .. }
        | TargetIntegerExpression::BitwiseNot { operand: index, .. }
        | TargetIntegerExpression::BitOp { operand: index, .. }
        | TargetIntegerExpression::IntegerWiden { operand: index, .. }
        | TargetIntegerExpression::IntegerExactCast { operand: index, .. } => {
            push_integer(index, stack);
        }
        TargetIntegerExpression::BitwiseAnd { left, right, .. }
        | TargetIntegerExpression::BitwiseOr { left, right, .. }
        | TargetIntegerExpression::BitwiseXor { left, right, .. }
        | TargetIntegerExpression::Shift {
            value: left,
            count: right,
            ..
        }
        | TargetIntegerExpression::Arithmetic { left, right, .. } => {
            push_integer(left, stack);
            push_integer(right, stack);
        }
        TargetIntegerExpression::Trapping { left, right, .. } => {
            push_integer(left, stack);
            if let Some(right) = right {
                push_integer(right, stack);
            }
        }
    }
}

enum EqWork<'a> {
    Integer(&'a TargetIntegerExpression, &'a TargetIntegerExpression),
    Boolean(&'a TargetBooleanExpression, &'a TargetBooleanExpression),
    ByteView(&'a TargetByteView, &'a TargetByteView),
}

// Iterative structural equality; pushes right before left so LIFO visits left first.
fn trees_equal(initial: EqWork<'_>) -> bool {
    let mut stack = Vec::new();
    let mut current = Some(initial);
    while let Some(pair) = current.take().or_else(|| stack.pop()) {
        match pair {
            EqWork::ByteView(left, right) => {
                if std::ptr::eq(left, right) {
                    continue;
                }
                match (left, right) {
                    (
                        TargetByteView::Result {
                            psi_operation: l_op,
                            place: l_place,
                            structural_type: l_ty,
                        },
                        TargetByteView::Result {
                            psi_operation: r_op,
                            place: r_place,
                            structural_type: r_ty,
                        },
                    )
                    | (
                        TargetByteView::Owned {
                            psi_operation: l_op,
                            place: l_place,
                            structural_type: l_ty,
                        },
                        TargetByteView::Owned {
                            psi_operation: r_op,
                            place: r_place,
                            structural_type: r_ty,
                        },
                    )
                    | (
                        TargetByteView::Literal {
                            psi_operation: l_op,
                            place: l_place,
                            structural_type: l_ty,
                        },
                        TargetByteView::Literal {
                            psi_operation: r_op,
                            place: r_place,
                            structural_type: r_ty,
                        },
                    ) => {
                        if l_op != r_op || l_place != r_place || l_ty != r_ty {
                            return false;
                        }
                    }
                    (
                        TargetByteView::BlockParameter {
                            block: l_block,
                            place: l_place,
                            structural_type: l_ty,
                        },
                        TargetByteView::BlockParameter {
                            block: r_block,
                            place: r_place,
                            structural_type: r_ty,
                        },
                    ) => {
                        if l_block != r_block || l_place != r_place || l_ty != r_ty {
                            return false;
                        }
                    }
                    (
                        TargetByteView::Parameter {
                            place: l_place,
                            placement: l_placement,
                        },
                        TargetByteView::Parameter {
                            place: r_place,
                            placement: r_placement,
                        },
                    ) => {
                        if l_place != r_place || l_placement != r_placement {
                            return false;
                        }
                    }
                    (
                        TargetByteView::Subslice {
                            psi_operation: l_op,
                            place: l_place,
                            source: l_source,
                            indices: l_indices,
                            start: l_start,
                            end: l_end,
                            length: l_length,
                            obligation: l_obligation,
                        },
                        TargetByteView::Subslice {
                            psi_operation: r_op,
                            place: r_place,
                            source: r_source,
                            indices: r_indices,
                            start: r_start,
                            end: r_end,
                            length: r_length,
                            obligation: r_obligation,
                        },
                    ) => {
                        if l_op != r_op
                            || l_place != r_place
                            || l_source != r_source
                            || l_indices != r_indices
                            || l_length != r_length
                            || l_obligation != r_obligation
                        {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_end, r_end));
                        stack.push(EqWork::Integer(l_start, r_start));
                    }
                    _ => return false,
                }
            }
            EqWork::Boolean(left, right) => {
                if std::ptr::eq(left, right) {
                    continue;
                }
                match (left, right) {
                    (
                        TargetBooleanExpression::BlockParameter(left_param),
                        TargetBooleanExpression::BlockParameter(right_param),
                    ) => {
                        if left_param != right_param {
                            return false;
                        }
                    }
                    (
                        TargetBooleanExpression::ScalarHome(left_home),
                        TargetBooleanExpression::ScalarHome(right_home),
                    ) => {
                        if left_home != right_home {
                            return false;
                        }
                    }
                    (
                        TargetBooleanExpression::Immediate {
                            source_value: l_val,
                            value: l_b,
                        },
                        TargetBooleanExpression::Immediate {
                            source_value: r_val,
                            value: r_b,
                        },
                    ) => {
                        if l_val != r_val || l_b != r_b {
                            return false;
                        }
                    }
                    (
                        TargetBooleanExpression::Parameter {
                            source_value: l_val,
                            parameter_index: l_idx,
                            location: l_loc,
                        },
                        TargetBooleanExpression::Parameter {
                            source_value: r_val,
                            parameter_index: r_idx,
                            location: r_loc,
                        },
                    ) => {
                        if l_val != r_val || l_idx != r_idx || l_loc != r_loc {
                            return false;
                        }
                    }
                    (
                        TargetBooleanExpression::ElementViewRead {
                            psi_operation: l_op,
                            source_value: l_val,
                            source: l_src,
                            indices: l_indices,
                            index: l_index,
                            length: l_len,
                            obligation: l_ob,
                            path: l_path,
                            element_byte_offset: l_off,
                        },
                        TargetBooleanExpression::ElementViewRead {
                            psi_operation: r_op,
                            source_value: r_val,
                            source: r_src,
                            indices: r_indices,
                            index: r_index,
                            length: r_len,
                            obligation: r_ob,
                            path: r_path,
                            element_byte_offset: r_off,
                        },
                    ) => {
                        if l_op != r_op
                            || l_val != r_val
                            || l_src != r_src
                            || l_indices != r_indices
                            || l_len != r_len
                            || l_ob != r_ob
                            || l_path != r_path
                            || l_off != r_off
                        {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_index, r_index));
                    }
                    (
                        TargetBooleanExpression::StructuralField {
                            psi_operation: l_op,
                            source_value: l_val,
                            source: l_src,
                            field: l_field,
                            source_placement: l_place,
                            field_byte_offset: l_off,
                        },
                        TargetBooleanExpression::StructuralField {
                            psi_operation: r_op,
                            source_value: r_val,
                            source: r_src,
                            field: r_field,
                            source_placement: r_place,
                            field_byte_offset: r_off,
                        },
                    ) => {
                        if l_op != r_op
                            || l_val != r_val
                            || l_src != r_src
                            || l_field != r_field
                            || l_place != r_place
                            || l_off != r_off
                        {
                            return false;
                        }
                    }
                    (
                        TargetBooleanExpression::Not {
                            psi_operation: l_op,
                            operand: l_operand,
                        },
                        TargetBooleanExpression::Not {
                            psi_operation: r_op,
                            operand: r_operand,
                        },
                    ) => {
                        if l_op != r_op {
                            return false;
                        }
                        stack.push(EqWork::Boolean(l_operand, r_operand));
                    }
                    (
                        TargetBooleanExpression::Equal {
                            psi_operation: l_op,
                            left: l_left,
                            right: l_right,
                        },
                        TargetBooleanExpression::Equal {
                            psi_operation: r_op,
                            left: r_left,
                            right: r_right,
                        },
                    ) => {
                        if l_op != r_op {
                            return false;
                        }
                        stack.push(EqWork::Boolean(l_right, r_right));
                        stack.push(EqWork::Boolean(l_left, r_left));
                    }
                    (
                        TargetBooleanExpression::IntegerEqual {
                            psi_operation: l_op,
                            scalar_type: l_st,
                            right_scalar_type: l_rst,
                            left: l_left,
                            right: l_right,
                        },
                        TargetBooleanExpression::IntegerEqual {
                            psi_operation: r_op,
                            scalar_type: r_st,
                            right_scalar_type: r_rst,
                            left: r_left,
                            right: r_right,
                        },
                    )
                    | (
                        TargetBooleanExpression::IntegerLessThan {
                            psi_operation: l_op,
                            scalar_type: l_st,
                            right_scalar_type: l_rst,
                            left: l_left,
                            right: l_right,
                        },
                        TargetBooleanExpression::IntegerLessThan {
                            psi_operation: r_op,
                            scalar_type: r_st,
                            right_scalar_type: r_rst,
                            left: r_left,
                            right: r_right,
                        },
                    )
                    | (
                        TargetBooleanExpression::IntegerLessOrEqual {
                            psi_operation: l_op,
                            scalar_type: l_st,
                            right_scalar_type: l_rst,
                            left: l_left,
                            right: l_right,
                        },
                        TargetBooleanExpression::IntegerLessOrEqual {
                            psi_operation: r_op,
                            scalar_type: r_st,
                            right_scalar_type: r_rst,
                            left: r_left,
                            right: r_right,
                        },
                    ) => {
                        if l_op != r_op || l_st != r_st || l_rst != r_rst {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_right, r_right));
                        stack.push(EqWork::Integer(l_left, r_left));
                    }
                    (
                        TargetBooleanExpression::ByteSequencePredicate {
                            psi_operation: l_op,
                            source_value: l_val,
                            operand: l_operand,
                            predicate: l_pred,
                        },
                        TargetBooleanExpression::ByteSequencePredicate {
                            psi_operation: r_op,
                            source_value: r_val,
                            operand: r_operand,
                            predicate: r_pred,
                        },
                    ) => {
                        if l_op != r_op
                            || l_val != r_val
                            || l_operand != r_operand
                            || l_pred != r_pred
                        {
                            return false;
                        }
                    }
                    (
                        TargetBooleanExpression::ByteSequenceEqual {
                            psi_operation: l_op,
                            source_value: l_val,
                            left: l_left,
                            right: l_right,
                        },
                        TargetBooleanExpression::ByteSequenceEqual {
                            psi_operation: r_op,
                            source_value: r_val,
                            left: r_left,
                            right: r_right,
                        },
                    ) => {
                        if l_op != r_op || l_val != r_val || l_left != r_left || l_right != r_right
                        {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            EqWork::Integer(left, right) => {
                if std::ptr::eq(left, right) {
                    continue;
                }
                match (left, right) {
                    (
                        TargetIntegerExpression::BlockParameter(left_param),
                        TargetIntegerExpression::BlockParameter(right_param),
                    ) => {
                        if left_param != right_param {
                            return false;
                        }
                    }
                    (
                        TargetIntegerExpression::ScalarHome(left_home),
                        TargetIntegerExpression::ScalarHome(right_home),
                    ) => {
                        if left_home != right_home {
                            return false;
                        }
                    }
                    (
                        TargetIntegerExpression::ByteSequenceRead {
                            psi_operation: l_op,
                            source_value: l_val,
                            source: l_src,
                            indices: l_indices,
                            index: l_index,
                            length: l_len,
                            obligation: l_ob,
                        },
                        TargetIntegerExpression::ByteSequenceRead {
                            psi_operation: r_op,
                            source_value: r_val,
                            source: r_src,
                            indices: r_indices,
                            index: r_index,
                            length: r_len,
                            obligation: r_ob,
                        },
                    ) => {
                        if l_op != r_op
                            || l_val != r_val
                            || l_src != r_src
                            || l_indices != r_indices
                            || l_len != r_len
                            || l_ob != r_ob
                        {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_index, r_index));
                    }
                    (
                        TargetIntegerExpression::ByteSequenceLength {
                            psi_operation: l_op,
                            source_value: l_val,
                            source: l_src,
                            indices: l_indices,
                            length_byte_offset: l_off,
                        },
                        TargetIntegerExpression::ByteSequenceLength {
                            psi_operation: r_op,
                            source_value: r_val,
                            source: r_src,
                            indices: r_indices,
                            length_byte_offset: r_off,
                        },
                    )
                    | (
                        TargetIntegerExpression::ElementViewLength {
                            psi_operation: l_op,
                            source_value: l_val,
                            source: l_src,
                            indices: l_indices,
                            length_byte_offset: l_off,
                        },
                        TargetIntegerExpression::ElementViewLength {
                            psi_operation: r_op,
                            source_value: r_val,
                            source: r_src,
                            indices: r_indices,
                            length_byte_offset: r_off,
                        },
                    ) => {
                        if l_op != r_op
                            || l_val != r_val
                            || l_src != r_src
                            || l_indices != r_indices
                            || l_off != r_off
                        {
                            return false;
                        }
                    }
                    (
                        TargetIntegerExpression::ElementViewRead {
                            psi_operation: l_op,
                            source_value: l_val,
                            source: l_src,
                            indices: l_indices,
                            index: l_index,
                            length: l_len,
                            obligation: l_ob,
                            path: l_path,
                            element_byte_offset: l_off,
                        },
                        TargetIntegerExpression::ElementViewRead {
                            psi_operation: r_op,
                            source_value: r_val,
                            source: r_src,
                            indices: r_indices,
                            index: r_index,
                            length: r_len,
                            obligation: r_ob,
                            path: r_path,
                            element_byte_offset: r_off,
                        },
                    ) => {
                        if l_op != r_op
                            || l_val != r_val
                            || l_src != r_src
                            || l_indices != r_indices
                            || l_len != r_len
                            || l_ob != r_ob
                            || l_path != r_path
                            || l_off != r_off
                        {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_index, r_index));
                    }
                    (
                        TargetIntegerExpression::Immediate {
                            source_value: l_val,
                            value: l_v,
                        },
                        TargetIntegerExpression::Immediate {
                            source_value: r_val,
                            value: r_v,
                        },
                    ) => {
                        if l_val != r_val || l_v != r_v {
                            return false;
                        }
                    }
                    (
                        TargetIntegerExpression::Parameter {
                            source_value: l_val,
                            parameter_index: l_idx,
                            location: l_loc,
                        },
                        TargetIntegerExpression::Parameter {
                            source_value: r_val,
                            parameter_index: r_idx,
                            location: r_loc,
                        },
                    ) => {
                        if l_val != r_val || l_idx != r_idx || l_loc != r_loc {
                            return false;
                        }
                    }
                    (
                        TargetIntegerExpression::StructuralField {
                            psi_operation: l_op,
                            source_value: l_val,
                            source: l_src,
                            field: l_field,
                            source_placement: l_place,
                            field_byte_offset: l_off,
                            integer_type: l_ty,
                        },
                        TargetIntegerExpression::StructuralField {
                            psi_operation: r_op,
                            source_value: r_val,
                            source: r_src,
                            field: r_field,
                            source_placement: r_place,
                            field_byte_offset: r_off,
                            integer_type: r_ty,
                        },
                    ) => {
                        if l_op != r_op
                            || l_val != r_val
                            || l_src != r_src
                            || l_field != r_field
                            || l_place != r_place
                            || l_off != r_off
                            || l_ty != r_ty
                        {
                            return false;
                        }
                    }
                    (
                        TargetIntegerExpression::BitwiseNot {
                            psi_operation: l_op,
                            operand: l_operand,
                        },
                        TargetIntegerExpression::BitwiseNot {
                            psi_operation: r_op,
                            operand: r_operand,
                        },
                    ) => {
                        if l_op != r_op {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_operand, r_operand));
                    }
                    (
                        TargetIntegerExpression::BitOp {
                            psi_operation: l_op,
                            operation: l_kind,
                            operand: l_operand,
                        },
                        TargetIntegerExpression::BitOp {
                            psi_operation: r_op,
                            operation: r_kind,
                            operand: r_operand,
                        },
                    ) => {
                        if l_op != r_op || l_kind != r_kind {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_operand, r_operand));
                    }
                    (
                        TargetIntegerExpression::IntegerWiden {
                            psi_operation: l_op,
                            source_type: l_st,
                            operand: l_operand,
                        },
                        TargetIntegerExpression::IntegerWiden {
                            psi_operation: r_op,
                            source_type: r_st,
                            operand: r_operand,
                        },
                    ) => {
                        if l_op != r_op || l_st != r_st {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_operand, r_operand));
                    }
                    (
                        TargetIntegerExpression::IntegerExactCast {
                            psi_operation: l_op,
                            obligation: l_ob,
                            source_type: l_st,
                            operand: l_operand,
                        },
                        TargetIntegerExpression::IntegerExactCast {
                            psi_operation: r_op,
                            obligation: r_ob,
                            source_type: r_st,
                            operand: r_operand,
                        },
                    ) => {
                        if l_op != r_op || l_ob != r_ob || l_st != r_st {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_operand, r_operand));
                    }
                    (
                        TargetIntegerExpression::BitwiseAnd {
                            psi_operation: l_op,
                            left: l_left,
                            right: l_right,
                        },
                        TargetIntegerExpression::BitwiseAnd {
                            psi_operation: r_op,
                            left: r_left,
                            right: r_right,
                        },
                    )
                    | (
                        TargetIntegerExpression::BitwiseOr {
                            psi_operation: l_op,
                            left: l_left,
                            right: l_right,
                        },
                        TargetIntegerExpression::BitwiseOr {
                            psi_operation: r_op,
                            left: r_left,
                            right: r_right,
                        },
                    )
                    | (
                        TargetIntegerExpression::BitwiseXor {
                            psi_operation: l_op,
                            left: l_left,
                            right: l_right,
                        },
                        TargetIntegerExpression::BitwiseXor {
                            psi_operation: r_op,
                            left: r_left,
                            right: r_right,
                        },
                    ) => {
                        if l_op != r_op {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_right, r_right));
                        stack.push(EqWork::Integer(l_left, r_left));
                    }
                    (
                        TargetIntegerExpression::Shift {
                            psi_operation: l_op,
                            policy: l_policy,
                            direction: l_dir,
                            count_type: l_ct,
                            value: l_val,
                            count: l_cnt,
                        },
                        TargetIntegerExpression::Shift {
                            psi_operation: r_op,
                            policy: r_policy,
                            direction: r_dir,
                            count_type: r_ct,
                            value: r_val,
                            count: r_cnt,
                        },
                    ) => {
                        if l_op != r_op || l_policy != r_policy || l_dir != r_dir || l_ct != r_ct {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_cnt, r_cnt));
                        stack.push(EqWork::Integer(l_val, r_val));
                    }
                    (
                        TargetIntegerExpression::Arithmetic {
                            psi_operation: l_op,
                            arithmetic: l_arith,
                            left: l_left,
                            right: l_right,
                        },
                        TargetIntegerExpression::Arithmetic {
                            psi_operation: r_op,
                            arithmetic: r_arith,
                            left: r_left,
                            right: r_right,
                        },
                    ) => {
                        if l_op != r_op || l_arith != r_arith {
                            return false;
                        }
                        stack.push(EqWork::Integer(l_right, r_right));
                        stack.push(EqWork::Integer(l_left, r_left));
                    }
                    (
                        TargetIntegerExpression::Trapping {
                            psi_operation: l_op,
                            primitive: l_prim,
                            operand_type: l_ty,
                            left: l_left,
                            right: l_right,
                        },
                        TargetIntegerExpression::Trapping {
                            psi_operation: r_op,
                            primitive: r_prim,
                            operand_type: r_ty,
                            left: r_left,
                            right: r_right,
                        },
                    ) => {
                        if l_op != r_op || l_prim != r_prim || l_ty != r_ty {
                            return false;
                        }
                        match (l_right, r_right) {
                            (Some(l_right), Some(r_right)) => {
                                stack.push(EqWork::Integer(l_right, r_right));
                            }
                            (None, None) => {}
                            _ => return false,
                        }
                        stack.push(EqWork::Integer(l_left, r_left));
                    }
                    _ => return false,
                }
            }
        }
    }
    true
}

#[derive(Default)]
struct CloneBuffers {
    integers: Vec<TargetIntegerExpression>,
    booleans: Vec<TargetBooleanExpression>,
    byte_views: Vec<TargetByteView>,
}

enum CloneFrame {
    ByteViewSubslice {
        psi_operation: OperationId,
        place: PlaceId,
        source: terminal_psi::StructuralArgument,
        indices: Vec<crate::TargetStructuralRuntimeIndex>,
        length: ValueId,
        obligation: ObligationId,
    },
    BooleanElementViewRead {
        psi_operation: OperationId,
        source_value: ValueId,
        source: terminal_psi::StructuralArgument,
        indices: Vec<crate::TargetStructuralRuntimeIndex>,
        length: ValueId,
        obligation: ObligationId,
        path: Vec<StructuralPathSegment>,
        element_byte_offset: u32,
    },
    BooleanNot {
        psi_operation: OperationId,
    },
    BooleanEqual {
        psi_operation: OperationId,
    },
    BooleanIntegerEqual {
        psi_operation: OperationId,
        scalar_type: IntegerType,
        right_scalar_type: IntegerType,
    },
    BooleanIntegerLessThan {
        psi_operation: OperationId,
        scalar_type: IntegerType,
        right_scalar_type: IntegerType,
    },
    BooleanIntegerLessOrEqual {
        psi_operation: OperationId,
        scalar_type: IntegerType,
        right_scalar_type: IntegerType,
    },
    IntegerByteSequenceRead {
        psi_operation: OperationId,
        source_value: ValueId,
        source: terminal_psi::StructuralArgument,
        indices: Vec<crate::TargetStructuralRuntimeIndex>,
        length: ValueId,
        obligation: ObligationId,
    },
    IntegerElementViewRead {
        psi_operation: OperationId,
        source_value: ValueId,
        source: terminal_psi::StructuralArgument,
        indices: Vec<crate::TargetStructuralRuntimeIndex>,
        length: ValueId,
        obligation: ObligationId,
        path: Vec<StructuralPathSegment>,
        element_byte_offset: u32,
    },
    IntegerBitwiseNot {
        psi_operation: OperationId,
    },
    IntegerBitOp {
        psi_operation: OperationId,
        operation: semantic_vocabulary::ScalarBitOperation,
    },
    IntegerWiden {
        psi_operation: OperationId,
        source_type: IntegerType,
    },
    IntegerExactCast {
        psi_operation: OperationId,
        obligation: ObligationId,
        source_type: IntegerType,
    },
    IntegerBitwiseAnd {
        psi_operation: OperationId,
    },
    IntegerBitwiseOr {
        psi_operation: OperationId,
    },
    IntegerBitwiseXor {
        psi_operation: OperationId,
    },
    IntegerShift {
        psi_operation: OperationId,
        policy: IntegerShiftPolicy,
        direction: IntegerShiftDirection,
        count_type: IntegerType,
    },
    IntegerArithmetic {
        psi_operation: OperationId,
        arithmetic: IntegerArithmetic,
    },
    IntegerTrapping {
        psi_operation: OperationId,
        primitive: terminal_psi::TrappingIntegerPrimitive,
        operand_type: IntegerType,
        has_right: bool,
    },
}

enum CloneWork<'a> {
    VisitByteView(&'a TargetByteView),
    VisitBoolean(&'a TargetBooleanExpression),
    VisitInteger(&'a TargetIntegerExpression),
    Build(CloneFrame),
}

fn try_clone_leaf_byte_view(view: &TargetByteView) -> Option<TargetByteView> {
    match view {
        TargetByteView::Result {
            psi_operation,
            place,
            structural_type,
        } => Some(TargetByteView::Result {
            psi_operation: *psi_operation,
            place: *place,
            structural_type: *structural_type,
        }),
        TargetByteView::Owned {
            psi_operation,
            place,
            structural_type,
        } => Some(TargetByteView::Owned {
            psi_operation: *psi_operation,
            place: *place,
            structural_type: *structural_type,
        }),
        TargetByteView::Literal {
            psi_operation,
            place,
            structural_type,
        } => Some(TargetByteView::Literal {
            psi_operation: *psi_operation,
            place: *place,
            structural_type: *structural_type,
        }),
        TargetByteView::BlockParameter {
            block,
            place,
            structural_type,
        } => Some(TargetByteView::BlockParameter {
            block: *block,
            place: *place,
            structural_type: *structural_type,
        }),
        TargetByteView::Parameter { place, placement } => Some(TargetByteView::Parameter {
            place: *place,
            placement: placement.clone(),
        }),
        TargetByteView::Subslice { .. } => None,
    }
}

fn try_clone_leaf_boolean(expr: &TargetBooleanExpression) -> Option<TargetBooleanExpression> {
    match expr {
        TargetBooleanExpression::BlockParameter(parameter) => {
            Some(TargetBooleanExpression::BlockParameter(*parameter))
        }
        TargetBooleanExpression::ScalarHome(home) => {
            Some(TargetBooleanExpression::ScalarHome(*home))
        }
        TargetBooleanExpression::Immediate {
            source_value,
            value,
        } => Some(TargetBooleanExpression::Immediate {
            source_value: *source_value,
            value: *value,
        }),
        TargetBooleanExpression::Parameter {
            source_value,
            parameter_index,
            location,
        } => Some(TargetBooleanExpression::Parameter {
            source_value: *source_value,
            parameter_index: *parameter_index,
            location: *location,
        }),
        TargetBooleanExpression::StructuralField {
            psi_operation,
            source_value,
            source,
            field,
            source_placement,
            field_byte_offset,
        } => Some(TargetBooleanExpression::StructuralField {
            psi_operation: *psi_operation,
            source_value: *source_value,
            source: *source,
            field: *field,
            source_placement: source_placement.clone(),
            field_byte_offset: *field_byte_offset,
        }),
        TargetBooleanExpression::ByteSequencePredicate {
            psi_operation,
            source_value,
            operand,
            predicate,
        } => Some(TargetBooleanExpression::ByteSequencePredicate {
            psi_operation: *psi_operation,
            source_value: *source_value,
            operand: operand.clone(),
            predicate: *predicate,
        }),
        TargetBooleanExpression::ByteSequenceEqual {
            psi_operation,
            source_value,
            left,
            right,
        } => Some(TargetBooleanExpression::ByteSequenceEqual {
            psi_operation: *psi_operation,
            source_value: *source_value,
            left: left.clone(),
            right: right.clone(),
        }),
        TargetBooleanExpression::ElementViewRead { .. }
        | TargetBooleanExpression::Not { .. }
        | TargetBooleanExpression::Equal { .. }
        | TargetBooleanExpression::IntegerEqual { .. }
        | TargetBooleanExpression::IntegerLessThan { .. }
        | TargetBooleanExpression::IntegerLessOrEqual { .. } => None,
    }
}

fn try_clone_leaf_integer(expr: &TargetIntegerExpression) -> Option<TargetIntegerExpression> {
    match expr {
        TargetIntegerExpression::BlockParameter(parameter) => {
            Some(TargetIntegerExpression::BlockParameter(*parameter))
        }
        TargetIntegerExpression::ScalarHome(home) => {
            Some(TargetIntegerExpression::ScalarHome(*home))
        }
        TargetIntegerExpression::ByteSequenceLength {
            psi_operation,
            source_value,
            source,
            indices,
            length_byte_offset,
        } => Some(TargetIntegerExpression::ByteSequenceLength {
            psi_operation: *psi_operation,
            source_value: *source_value,
            source: source.clone(),
            indices: indices.clone(),
            length_byte_offset: *length_byte_offset,
        }),
        TargetIntegerExpression::ElementViewLength {
            psi_operation,
            source_value,
            source,
            indices,
            length_byte_offset,
        } => Some(TargetIntegerExpression::ElementViewLength {
            psi_operation: *psi_operation,
            source_value: *source_value,
            source: source.clone(),
            indices: indices.clone(),
            length_byte_offset: *length_byte_offset,
        }),
        TargetIntegerExpression::Immediate {
            source_value,
            value,
        } => Some(TargetIntegerExpression::Immediate {
            source_value: *source_value,
            value: *value,
        }),
        TargetIntegerExpression::Parameter {
            source_value,
            parameter_index,
            location,
        } => Some(TargetIntegerExpression::Parameter {
            source_value: *source_value,
            parameter_index: *parameter_index,
            location: *location,
        }),
        TargetIntegerExpression::StructuralField {
            psi_operation,
            source_value,
            source,
            field,
            source_placement,
            field_byte_offset,
            integer_type,
        } => Some(TargetIntegerExpression::StructuralField {
            psi_operation: *psi_operation,
            source_value: *source_value,
            source: *source,
            field: *field,
            source_placement: source_placement.clone(),
            field_byte_offset: *field_byte_offset,
            integer_type: *integer_type,
        }),
        TargetIntegerExpression::ByteSequenceRead { .. }
        | TargetIntegerExpression::ElementViewRead { .. }
        | TargetIntegerExpression::BitwiseNot { .. }
        | TargetIntegerExpression::BitOp { .. }
        | TargetIntegerExpression::IntegerWiden { .. }
        | TargetIntegerExpression::IntegerExactCast { .. }
        | TargetIntegerExpression::BitwiseAnd { .. }
        | TargetIntegerExpression::BitwiseOr { .. }
        | TargetIntegerExpression::BitwiseXor { .. }
        | TargetIntegerExpression::Shift { .. }
        | TargetIntegerExpression::Arithmetic { .. }
        | TargetIntegerExpression::Trapping { .. } => None,
    }
}

// Post-order iterative clone: pushes `Build(frame)` before children and pushes
// children right-before-left so `built` receives left then right, letting `Build`
// pop right then left to reconstruct each parent node.
fn run_clone<'a>(mut work: Vec<CloneWork<'a>>, built: &mut CloneBuffers) {
    while let Some(task) = work.pop() {
        match task {
            CloneWork::VisitByteView(view) => {
                if let Some(leaf) = try_clone_leaf_byte_view(view) {
                    built.byte_views.push(leaf);
                } else if let TargetByteView::Subslice {
                    psi_operation,
                    place,
                    source,
                    indices,
                    start,
                    end,
                    length,
                    obligation,
                } = view
                {
                    work.push(CloneWork::Build(CloneFrame::ByteViewSubslice {
                        psi_operation: *psi_operation,
                        place: *place,
                        source: source.clone(),
                        indices: indices.clone(),
                        length: *length,
                        obligation: *obligation,
                    }));
                    work.push(CloneWork::VisitInteger(end));
                    work.push(CloneWork::VisitInteger(start));
                }
            }
            CloneWork::VisitBoolean(expr) => {
                if let Some(leaf) = try_clone_leaf_boolean(expr) {
                    built.booleans.push(leaf);
                    continue;
                }
                match expr {
                    TargetBooleanExpression::BlockParameter(_)
                    | TargetBooleanExpression::ScalarHome(_)
                    | TargetBooleanExpression::Immediate { .. }
                    | TargetBooleanExpression::Parameter { .. }
                    | TargetBooleanExpression::StructuralField { .. }
                    | TargetBooleanExpression::ByteSequencePredicate { .. }
                    | TargetBooleanExpression::ByteSequenceEqual { .. } => unreachable!(),
                    TargetBooleanExpression::ElementViewRead {
                        psi_operation,
                        source_value,
                        source,
                        indices,
                        index,
                        length,
                        obligation,
                        path,
                        element_byte_offset,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::BooleanElementViewRead {
                            psi_operation: *psi_operation,
                            source_value: *source_value,
                            source: source.clone(),
                            indices: indices.clone(),
                            length: *length,
                            obligation: *obligation,
                            path: path.clone(),
                            element_byte_offset: *element_byte_offset,
                        }));
                        work.push(CloneWork::VisitInteger(index));
                    }
                    TargetBooleanExpression::Not {
                        psi_operation,
                        operand,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::BooleanNot {
                            psi_operation: *psi_operation,
                        }));
                        work.push(CloneWork::VisitBoolean(operand));
                    }
                    TargetBooleanExpression::Equal {
                        psi_operation,
                        left,
                        right,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::BooleanEqual {
                            psi_operation: *psi_operation,
                        }));
                        work.push(CloneWork::VisitBoolean(right));
                        work.push(CloneWork::VisitBoolean(left));
                    }
                    TargetBooleanExpression::IntegerEqual {
                        psi_operation,
                        scalar_type,
                        right_scalar_type,
                        left,
                        right,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::BooleanIntegerEqual {
                            psi_operation: *psi_operation,
                            scalar_type: *scalar_type,
                            right_scalar_type: *right_scalar_type,
                        }));
                        work.push(CloneWork::VisitInteger(right));
                        work.push(CloneWork::VisitInteger(left));
                    }
                    TargetBooleanExpression::IntegerLessThan {
                        psi_operation,
                        scalar_type,
                        right_scalar_type,
                        left,
                        right,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::BooleanIntegerLessThan {
                            psi_operation: *psi_operation,
                            scalar_type: *scalar_type,
                            right_scalar_type: *right_scalar_type,
                        }));
                        work.push(CloneWork::VisitInteger(right));
                        work.push(CloneWork::VisitInteger(left));
                    }
                    TargetBooleanExpression::IntegerLessOrEqual {
                        psi_operation,
                        scalar_type,
                        right_scalar_type,
                        left,
                        right,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::BooleanIntegerLessOrEqual {
                            psi_operation: *psi_operation,
                            scalar_type: *scalar_type,
                            right_scalar_type: *right_scalar_type,
                        }));
                        work.push(CloneWork::VisitInteger(right));
                        work.push(CloneWork::VisitInteger(left));
                    }
                }
            }
            CloneWork::VisitInteger(expr) => {
                if let Some(leaf) = try_clone_leaf_integer(expr) {
                    built.integers.push(leaf);
                    continue;
                }
                match expr {
                    TargetIntegerExpression::BlockParameter(_)
                    | TargetIntegerExpression::ScalarHome(_)
                    | TargetIntegerExpression::ByteSequenceLength { .. }
                    | TargetIntegerExpression::ElementViewLength { .. }
                    | TargetIntegerExpression::Immediate { .. }
                    | TargetIntegerExpression::Parameter { .. }
                    | TargetIntegerExpression::StructuralField { .. } => unreachable!(),
                    TargetIntegerExpression::ByteSequenceRead {
                        psi_operation,
                        source_value,
                        source,
                        indices,
                        index,
                        length,
                        obligation,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerByteSequenceRead {
                            psi_operation: *psi_operation,
                            source_value: *source_value,
                            source: source.clone(),
                            indices: indices.clone(),
                            length: *length,
                            obligation: *obligation,
                        }));
                        work.push(CloneWork::VisitInteger(index));
                    }
                    TargetIntegerExpression::ElementViewRead {
                        psi_operation,
                        source_value,
                        source,
                        indices,
                        index,
                        length,
                        obligation,
                        path,
                        element_byte_offset,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerElementViewRead {
                            psi_operation: *psi_operation,
                            source_value: *source_value,
                            source: source.clone(),
                            indices: indices.clone(),
                            length: *length,
                            obligation: *obligation,
                            path: path.clone(),
                            element_byte_offset: *element_byte_offset,
                        }));
                        work.push(CloneWork::VisitInteger(index));
                    }
                    TargetIntegerExpression::BitwiseNot {
                        psi_operation,
                        operand,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerBitwiseNot {
                            psi_operation: *psi_operation,
                        }));
                        work.push(CloneWork::VisitInteger(operand));
                    }
                    TargetIntegerExpression::BitOp {
                        psi_operation,
                        operation,
                        operand,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerBitOp {
                            psi_operation: *psi_operation,
                            operation: *operation,
                        }));
                        work.push(CloneWork::VisitInteger(operand));
                    }
                    TargetIntegerExpression::IntegerWiden {
                        psi_operation,
                        source_type,
                        operand,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerWiden {
                            psi_operation: *psi_operation,
                            source_type: *source_type,
                        }));
                        work.push(CloneWork::VisitInteger(operand));
                    }
                    TargetIntegerExpression::IntegerExactCast {
                        psi_operation,
                        obligation,
                        source_type,
                        operand,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerExactCast {
                            psi_operation: *psi_operation,
                            obligation: *obligation,
                            source_type: *source_type,
                        }));
                        work.push(CloneWork::VisitInteger(operand));
                    }
                    TargetIntegerExpression::BitwiseAnd {
                        psi_operation,
                        left,
                        right,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerBitwiseAnd {
                            psi_operation: *psi_operation,
                        }));
                        work.push(CloneWork::VisitInteger(right));
                        work.push(CloneWork::VisitInteger(left));
                    }
                    TargetIntegerExpression::BitwiseOr {
                        psi_operation,
                        left,
                        right,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerBitwiseOr {
                            psi_operation: *psi_operation,
                        }));
                        work.push(CloneWork::VisitInteger(right));
                        work.push(CloneWork::VisitInteger(left));
                    }
                    TargetIntegerExpression::BitwiseXor {
                        psi_operation,
                        left,
                        right,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerBitwiseXor {
                            psi_operation: *psi_operation,
                        }));
                        work.push(CloneWork::VisitInteger(right));
                        work.push(CloneWork::VisitInteger(left));
                    }
                    TargetIntegerExpression::Shift {
                        psi_operation,
                        policy,
                        direction,
                        count_type,
                        value,
                        count,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerShift {
                            psi_operation: *psi_operation,
                            policy: *policy,
                            direction: *direction,
                            count_type: *count_type,
                        }));
                        work.push(CloneWork::VisitInteger(count));
                        work.push(CloneWork::VisitInteger(value));
                    }
                    TargetIntegerExpression::Arithmetic {
                        psi_operation,
                        arithmetic,
                        left,
                        right,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerArithmetic {
                            psi_operation: *psi_operation,
                            arithmetic: *arithmetic,
                        }));
                        work.push(CloneWork::VisitInteger(right));
                        work.push(CloneWork::VisitInteger(left));
                    }
                    TargetIntegerExpression::Trapping {
                        psi_operation,
                        primitive,
                        operand_type,
                        left,
                        right,
                    } => {
                        work.push(CloneWork::Build(CloneFrame::IntegerTrapping {
                            psi_operation: *psi_operation,
                            primitive: *primitive,
                            operand_type: *operand_type,
                            has_right: right.is_some(),
                        }));
                        if let Some(right) = right {
                            work.push(CloneWork::VisitInteger(right));
                        }
                        work.push(CloneWork::VisitInteger(left));
                    }
                }
            }
            CloneWork::Build(frame) => match frame {
                CloneFrame::ByteViewSubslice {
                    psi_operation,
                    place,
                    source,
                    indices,
                    length,
                    obligation,
                } => {
                    let end = Box::new(built.integers.pop().expect("cloned subslice end"));
                    let start = Box::new(built.integers.pop().expect("cloned subslice start"));
                    built.byte_views.push(TargetByteView::Subslice {
                        psi_operation,
                        place,
                        source,
                        indices,
                        start,
                        end,
                        length,
                        obligation,
                    });
                }
                CloneFrame::BooleanElementViewRead {
                    psi_operation,
                    source_value,
                    source,
                    indices,
                    length,
                    obligation,
                    path,
                    element_byte_offset,
                } => {
                    let index = Box::new(built.integers.pop().expect("cloned index"));
                    built
                        .booleans
                        .push(TargetBooleanExpression::ElementViewRead {
                            psi_operation,
                            source_value,
                            source,
                            indices,
                            index,
                            length,
                            obligation,
                            path,
                            element_byte_offset,
                        });
                }
                CloneFrame::BooleanNot { psi_operation } => {
                    let operand = Box::new(built.booleans.pop().expect("cloned operand"));
                    built.booleans.push(TargetBooleanExpression::Not {
                        psi_operation,
                        operand,
                    });
                }
                CloneFrame::BooleanEqual { psi_operation } => {
                    let right = Box::new(built.booleans.pop().expect("cloned right"));
                    let left = Box::new(built.booleans.pop().expect("cloned left"));
                    built.booleans.push(TargetBooleanExpression::Equal {
                        psi_operation,
                        left,
                        right,
                    });
                }
                CloneFrame::BooleanIntegerEqual {
                    psi_operation,
                    scalar_type,
                    right_scalar_type,
                } => {
                    let right = Box::new(built.integers.pop().expect("cloned right"));
                    let left = Box::new(built.integers.pop().expect("cloned left"));
                    built.booleans.push(TargetBooleanExpression::IntegerEqual {
                        psi_operation,
                        scalar_type,
                        right_scalar_type,
                        left,
                        right,
                    });
                }
                CloneFrame::BooleanIntegerLessThan {
                    psi_operation,
                    scalar_type,
                    right_scalar_type,
                } => {
                    let right = Box::new(built.integers.pop().expect("cloned right"));
                    let left = Box::new(built.integers.pop().expect("cloned left"));
                    built
                        .booleans
                        .push(TargetBooleanExpression::IntegerLessThan {
                            psi_operation,
                            scalar_type,
                            right_scalar_type,
                            left,
                            right,
                        });
                }
                CloneFrame::BooleanIntegerLessOrEqual {
                    psi_operation,
                    scalar_type,
                    right_scalar_type,
                } => {
                    let right = Box::new(built.integers.pop().expect("cloned right"));
                    let left = Box::new(built.integers.pop().expect("cloned left"));
                    built
                        .booleans
                        .push(TargetBooleanExpression::IntegerLessOrEqual {
                            psi_operation,
                            scalar_type,
                            right_scalar_type,
                            left,
                            right,
                        });
                }
                CloneFrame::IntegerByteSequenceRead {
                    psi_operation,
                    source_value,
                    source,
                    indices,
                    length,
                    obligation,
                } => {
                    let index = Box::new(built.integers.pop().expect("cloned index"));
                    built
                        .integers
                        .push(TargetIntegerExpression::ByteSequenceRead {
                            psi_operation,
                            source_value,
                            source,
                            indices,
                            index,
                            length,
                            obligation,
                        });
                }
                CloneFrame::IntegerElementViewRead {
                    psi_operation,
                    source_value,
                    source,
                    indices,
                    length,
                    obligation,
                    path,
                    element_byte_offset,
                } => {
                    let index = Box::new(built.integers.pop().expect("cloned index"));
                    built
                        .integers
                        .push(TargetIntegerExpression::ElementViewRead {
                            psi_operation,
                            source_value,
                            source,
                            indices,
                            index,
                            length,
                            obligation,
                            path,
                            element_byte_offset,
                        });
                }
                CloneFrame::IntegerBitwiseNot { psi_operation } => {
                    let operand = Box::new(built.integers.pop().expect("cloned operand"));
                    built.integers.push(TargetIntegerExpression::BitwiseNot {
                        psi_operation,
                        operand,
                    });
                }
                CloneFrame::IntegerBitOp {
                    psi_operation,
                    operation,
                } => {
                    let operand = Box::new(built.integers.pop().expect("cloned operand"));
                    built.integers.push(TargetIntegerExpression::BitOp {
                        psi_operation,
                        operation,
                        operand,
                    });
                }
                CloneFrame::IntegerWiden {
                    psi_operation,
                    source_type,
                } => {
                    let operand = Box::new(built.integers.pop().expect("cloned operand"));
                    built.integers.push(TargetIntegerExpression::IntegerWiden {
                        psi_operation,
                        source_type,
                        operand,
                    });
                }
                CloneFrame::IntegerExactCast {
                    psi_operation,
                    obligation,
                    source_type,
                } => {
                    let operand = Box::new(built.integers.pop().expect("cloned operand"));
                    built
                        .integers
                        .push(TargetIntegerExpression::IntegerExactCast {
                            psi_operation,
                            obligation,
                            source_type,
                            operand,
                        });
                }
                CloneFrame::IntegerBitwiseAnd { psi_operation } => {
                    let right = Box::new(built.integers.pop().expect("cloned right"));
                    let left = Box::new(built.integers.pop().expect("cloned left"));
                    built.integers.push(TargetIntegerExpression::BitwiseAnd {
                        psi_operation,
                        left,
                        right,
                    });
                }
                CloneFrame::IntegerBitwiseOr { psi_operation } => {
                    let right = Box::new(built.integers.pop().expect("cloned right"));
                    let left = Box::new(built.integers.pop().expect("cloned left"));
                    built.integers.push(TargetIntegerExpression::BitwiseOr {
                        psi_operation,
                        left,
                        right,
                    });
                }
                CloneFrame::IntegerBitwiseXor { psi_operation } => {
                    let right = Box::new(built.integers.pop().expect("cloned right"));
                    let left = Box::new(built.integers.pop().expect("cloned left"));
                    built.integers.push(TargetIntegerExpression::BitwiseXor {
                        psi_operation,
                        left,
                        right,
                    });
                }
                CloneFrame::IntegerShift {
                    psi_operation,
                    policy,
                    direction,
                    count_type,
                } => {
                    let count = Box::new(built.integers.pop().expect("cloned count"));
                    let value = Box::new(built.integers.pop().expect("cloned value"));
                    built.integers.push(TargetIntegerExpression::Shift {
                        psi_operation,
                        policy,
                        direction,
                        count_type,
                        value,
                        count,
                    });
                }
                CloneFrame::IntegerArithmetic {
                    psi_operation,
                    arithmetic,
                } => {
                    let right = Box::new(built.integers.pop().expect("cloned right"));
                    let left = Box::new(built.integers.pop().expect("cloned left"));
                    built.integers.push(TargetIntegerExpression::Arithmetic {
                        psi_operation,
                        arithmetic,
                        left,
                        right,
                    });
                }
                CloneFrame::IntegerTrapping {
                    psi_operation,
                    primitive,
                    operand_type,
                    has_right,
                } => {
                    let right = has_right
                        .then(|| Box::new(built.integers.pop().expect("cloned right operand")));
                    let left = Box::new(built.integers.pop().expect("cloned left operand"));
                    built.integers.push(TargetIntegerExpression::Trapping {
                        psi_operation,
                        primitive,
                        operand_type,
                        left,
                        right,
                    });
                }
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{TargetBooleanExpression, TargetByteView, TargetIntegerExpression};
    use semantic_vocabulary::{IntegerValue, ObligationId, OperationId, PlaceId, ValueId};

    const SMALL_STACK_BYTES: usize = 1024 * 1024;
    const DEEP_CHAIN: usize = 32_768;

    fn run_on_small_stack(body: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK_BYTES)
            .spawn(body)
            .expect("spawn small-stack target-expression test thread")
            .join()
            .expect("small-stack target-expression test must not overflow the stack");
    }

    #[test]
    fn deep_target_integer_and_boolean_expressions_clone_compare_and_drop_on_one_mib_stack() {
        run_on_small_stack(|| {
            let op = OperationId::new(1).expect("nonzero op");
            let val = ValueId::new(1).expect("nonzero val");
            let mut int_left = TargetIntegerExpression::Immediate {
                source_value: val,
                value: IntegerValue::Unsigned(1),
            };
            let mut int_right = TargetIntegerExpression::Immediate {
                source_value: val,
                value: IntegerValue::Unsigned(2),
            };
            let mut bool_left = TargetBooleanExpression::Immediate {
                source_value: val,
                value: true,
            };
            let mut bool_right = TargetBooleanExpression::Immediate {
                source_value: val,
                value: false,
            };
            for _ in 0..DEEP_CHAIN {
                int_left = TargetIntegerExpression::BitwiseNot {
                    psi_operation: op,
                    operand: Box::new(int_left),
                };
                int_right = TargetIntegerExpression::BitwiseNot {
                    psi_operation: op,
                    operand: Box::new(int_right),
                };
                bool_left = TargetBooleanExpression::Not {
                    psi_operation: op,
                    operand: Box::new(bool_left),
                };
                bool_right = TargetBooleanExpression::Not {
                    psi_operation: op,
                    operand: Box::new(bool_right),
                };
            }
            let int_cloned = int_left.clone();
            assert_eq!(int_left, int_cloned);
            assert_ne!(int_left, int_right);
            drop(int_cloned);
            drop(int_left);
            drop(int_right);

            let bool_cloned = bool_left.clone();
            assert_eq!(bool_left, bool_cloned);
            assert_ne!(bool_left, bool_right);
            drop(bool_cloned);
            drop(bool_left);
            drop(bool_right);
        });
    }

    #[test]
    fn deep_mutually_recursive_byte_view_and_integer_expression_runs_on_one_mib_stack() {
        run_on_small_stack(|| {
            let op = OperationId::new(1).expect("nonzero op");
            let val = ValueId::new(1).expect("nonzero val");
            let place = PlaceId::new(1).expect("nonzero place");
            let ob = ObligationId::new(1).expect("nonzero obligation");
            let source = terminal_psi::StructuralArgument {
                place,
                access: terminal_psi::StructuralAccess::SharedBorrow,
                path: Vec::new(),
            };
            let mut expr = TargetIntegerExpression::Immediate {
                source_value: val,
                value: IntegerValue::Unsigned(0),
            };
            for _ in 0..(DEEP_CHAIN / 2) {
                expr = TargetIntegerExpression::ByteSequenceRead {
                    psi_operation: op,
                    source_value: val,
                    source: source.clone(),
                    indices: Vec::new(),
                    index: Box::new(expr),
                    length: val,
                    obligation: ob,
                };
            }
            let cloned = expr.clone();
            assert_eq!(expr, cloned);
            drop(cloned);
            drop(expr);
            let view = TargetByteView::Subslice {
                psi_operation: op,
                place,
                source,
                indices: Vec::new(),
                start: Box::new(TargetIntegerExpression::Immediate {
                    source_value: val,
                    value: IntegerValue::Unsigned(0),
                }),
                end: Box::new(TargetIntegerExpression::Immediate {
                    source_value: val,
                    value: IntegerValue::Unsigned(1),
                }),
                length: val,
                obligation: ob,
            };
            let cloned_view = view.clone();
            assert_eq!(view, cloned_view);
            drop(cloned_view);
            drop(view);
        });
    }
}
