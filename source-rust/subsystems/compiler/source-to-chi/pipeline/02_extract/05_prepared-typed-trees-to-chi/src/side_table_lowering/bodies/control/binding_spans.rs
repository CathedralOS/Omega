// Record source bindings and exits for the lowered machine.

use super::*;

pub(super) fn record_statement_bindings(
    statement: &Statement,
    slot_names: &[String],
    names: &mut crate::MachineNames,
) {
    match statement {
        Statement::Observe { slot, value, .. } | Statement::Bind { slot, value } => {
            if let Some(name) = slot_names.get(*slot)
                && !name.is_empty()
            {
                let binder = names.intern_local_binder(name);
                record_expression_binding_spans(value, binder, names);
            }
        }
        Statement::Arm { target, .. } => record_target_binding_spans(target, names),
        Statement::Dispatch { arms, default, .. } => {
            for (_, target, _) in arms.iter() {
                record_target_binding_spans(target, names);
            }
            if let Some((target, _)) = default {
                record_target_binding_spans(target, names);
            }
        }
        Statement::AssemblyRegister { .. }
        | Statement::AssemblyGraph { .. }
        | Statement::RegisterAccess { .. }
        | Statement::GlobalDescriptorTable { .. }
        | Statement::FxState { .. }
        | Statement::PrivilegeExit { .. }
        | Statement::CaptureReference { .. }
        | Statement::Decompose { .. }
        | Statement::ProveCase { .. }
        | Statement::Declare { .. }
        | Statement::Witness { .. }
        | Statement::Store { .. }
        | Statement::Evaluate { .. } => {}
    }
}

pub(super) fn record_value_exits(
    statement: &Statement,
    exits: &mut Vec<(source_text::SourceSpan, usize)>,
) {
    let arms: Vec<(&Target, SourceOrigin)> = match statement {
        Statement::Arm { target, source, .. } => vec![(target, *source)],
        Statement::Dispatch { arms, default, .. } => arms
            .iter()
            .map(|(_, target, source)| (target, *source))
            .chain(default.iter().map(|(target, source)| (target, *source)))
            .collect(),
        _ => Vec::new(),
    };
    for (target, arm) in arms {
        let (Target::Value(value) | Target::AssemblyReturn(_, value), Some(arm)) =
            (target, arm.span())
        else {
            continue;
        };
        let Some(span) = value.source.span() else {
            continue;
        };
        let position = exits
            .iter()
            .find(|(exit, _)| *exit == arm)
            .map(|(_, position)| *position);
        if let Some(position) = position {
            exits.push((span, position));
        }
    }
}

pub(super) fn record_target_binding_spans(target: &Target, names: &mut crate::MachineNames) {
    if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
        record_expression_binding_spans(
            value,
            terminal_check_tables::names::BinderRef::ReturnValue,
            names,
        );
    }
}

pub(super) fn record_expression_binding_spans(
    expression: &Expression,
    binder: terminal_check_tables::names::BinderRef,
    output_machine_names: &mut crate::MachineNames,
) {
    if let Some(span) = expression.source.span() {
        output_machine_names.push_binding(span, binder);
    }
    match &expression.kind {
        ExpressionKind::TheoremApplication { arguments, .. } => {
            for argument in arguments.iter() {
                record_expression_binding_spans(argument, binder, output_machine_names);
            }
        }
        ExpressionKind::Atomic(operation) => {
            for operand in operation.inputs() {
                record_expression_binding_spans(operand, binder, output_machine_names);
            }
        }
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in inputs.iter() {
                record_expression_binding_spans(input, binder, output_machine_names);
            }
        }
        ExpressionKind::DescriptorControl(operation) => {
            for (input, _) in operation.inputs() {
                record_expression_binding_spans(input, binder, output_machine_names);
            }
        }
        ExpressionKind::SavedSubject(_)
        | ExpressionKind::Integer(_)
        | ExpressionKind::WideInteger(_)
        | ExpressionKind::Float(_)
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::NativeCodeLayout { .. }
        | ExpressionKind::MachineAddress { .. }
        | ExpressionKind::Zero
        | ExpressionKind::CpuSupports(_)
        | ExpressionKind::Boolean(_)
        | ExpressionKind::Slot(_) => {}
        ExpressionKind::CpuHint {
            operands: elements, ..
        }
        | ExpressionKind::PackedInteger {
            operands: elements, ..
        }
        | ExpressionKind::Array { elements } => {
            for element in elements.iter() {
                record_expression_binding_spans(element, binder, output_machine_names);
            }
        }
        ExpressionKind::CollectionSubslice {
            base, start, end, ..
        } => {
            for operand in std::iter::once(base.as_ref())
                .chain(start.as_deref())
                .chain(end.as_deref())
            {
                record_expression_binding_spans(operand, binder, output_machine_names);
            }
        }
        ExpressionKind::Index { base, index, .. }
        | ExpressionKind::ByteElement { base, index, .. }
        | ExpressionKind::ByteWordLoad { base, index, .. } => {
            record_expression_binding_spans(base, binder, output_machine_names);
            record_expression_binding_spans(index, binder, output_machine_names);
        }
        ExpressionKind::ScalarSelect {
            condition,
            when_true,
            when_false,
        } => {
            record_expression_binding_spans(condition, binder, output_machine_names);
            record_expression_binding_spans(when_true, binder, output_machine_names);
            record_expression_binding_spans(when_false, binder, output_machine_names);
        }
        ExpressionKind::ScalarClassify(operand)
        | ExpressionKind::ScalarDeclassify { value: operand, .. }
        | ExpressionKind::ReclassifyStorage(operand) => {
            record_expression_binding_spans(operand, binder, output_machine_names);
        }
        ExpressionKind::ByteWordStore {
            base, index, value, ..
        } => {
            record_expression_binding_spans(base, binder, output_machine_names);
            record_expression_binding_spans(index, binder, output_machine_names);
            record_expression_binding_spans(value, binder, output_machine_names);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, field) in fields.iter() {
                record_expression_binding_spans(field, binder, output_machine_names);
            }
        }
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::CollectionView { base, .. }
        | ExpressionKind::CollectionFixedArray { base, .. }
        | ExpressionKind::StorageLocation { place: base, .. }
        | ExpressionKind::CollectionMeasure { base, .. }
        | ExpressionKind::ByteSequencePredicate { base, .. } => {
            record_expression_binding_spans(base, binder, output_machine_names);
        }
        ExpressionKind::IsCase { subject, .. }
        | ExpressionKind::IntegerBitOp {
            operand: subject, ..
        } => record_expression_binding_spans(subject, binder, output_machine_names),
        ExpressionKind::Block { value, .. } => {
            if let Some(value) = value {
                record_expression_binding_spans(value, binder, output_machine_names);
            }
        }
        ExpressionKind::Borrow {
            place,
            window: Some(crate::body::BorrowWindow::Runtime { start, end }),
            ..
        } => {
            for operand in [place, start, end] {
                record_expression_binding_spans(operand, binder, output_machine_names);
            }
        }
        ExpressionKind::Borrow { place, .. }
        | ExpressionKind::EstablishAccessReference { place, .. } => {
            record_expression_binding_spans(place, binder, output_machine_names);
        }
        ExpressionKind::Match {
            subjects,
            arms,
            default,
            ..
        } => {
            for subject in subjects.iter() {
                record_expression_binding_spans(&subject.value, binder, output_machine_names);
            }
            for (_, arm) in arms.iter() {
                record_expression_binding_spans(arm, binder, output_machine_names);
            }
            if let Some(default) = default {
                record_expression_binding_spans(default, binder, output_machine_names);
            }
        }
        ExpressionKind::TestMembership {
            subject: left,
            predicate: right,
            ..
        }
        | ExpressionKind::Strict { left, right, .. }
        | ExpressionKind::ShortCircuit { left, right, .. } => {
            record_expression_binding_spans(left, binder, output_machine_names);
            record_expression_binding_spans(right, binder, output_machine_names);
        }
        ExpressionKind::NativeBorrow {
            operand,
            element_count,
            ..
        } => {
            record_expression_binding_spans(operand, binder, output_machine_names);
            if let Some(count) = element_count {
                record_expression_binding_spans(count, binder, output_machine_names);
            }
        }
        ExpressionKind::OwnedTemporary { value: operand, .. }
        | ExpressionKind::Not(operand)
        | ExpressionKind::BitwiseNot(operand)
        | ExpressionKind::Cast(operand)
        | ExpressionKind::Requalify(operand)
        | ExpressionKind::EstablishActivationClaim {
            committed: operand, ..
        }
        | ExpressionKind::ReleaseActivationClaim { claim: operand }
        | ExpressionKind::Referent(operand)
        | ExpressionKind::Establish { operand, .. }
        | ExpressionKind::RequireValueIndices { operand, .. } => {
            record_expression_binding_spans(operand, binder, output_machine_names);
        }
        ExpressionKind::Call {
            callee, arguments, ..
        } => {
            if let Some(operand) = callee.operand() {
                record_expression_binding_spans(operand, binder, output_machine_names);
            }
            for argument in arguments.iter() {
                record_expression_binding_spans(argument, binder, output_machine_names);
            }
        }
    }
}
