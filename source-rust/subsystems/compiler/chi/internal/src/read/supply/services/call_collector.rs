// Walks a lowered body to collect referenced hardware/native services and trace
// which caller formals (and projected paths) reach each indirect call site.

use arena::IdTable;
use semantic_vocabulary::{MachineId, ServiceReachId};
use std::sync::Arc;
use terminal_check_tables::Checked;

use super::union_services;
use crate::publication::identity as foreign;

use crate::body::{
    Body, CallTarget, Expression, ExpressionKind as E, RecordType, Signature, Statement,
    StorageShape, Target, ValueType,
};
use crate::publication::reach::SourceInvocation as Invocation;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct FormalSelection {
    position: u32, // Runtime parameter ordinal in the caller's signature.
    path: Vec<semantic_vocabulary::InvocationPathSegment>, // Projected field/case/index/referent steps from that formal.
    /// Reference carriers formed while selecting this caller place. A use
    /// of their referent denotes the selected place itself.
    borrows: usize,
}
impl FormalSelection {
    pub(super) fn invocation(
        &self,
        suffix: &[semantic_vocabulary::InvocationPathSegment],
        borrowed_formal: bool,
    ) -> Option<Invocation> {
        use semantic_vocabulary::InvocationPathSegment as Step;
        // Passing a borrowed formal already lends its referent. An owned
        // reference actual retains each still-present layer in the callee.
        let pending = self.borrows.saturating_sub(usize::from(borrowed_formal));
        let (through, suffix) = suffix.split_at_checked(pending)?;
        if !through.iter().all(|step| *step == Step::Referent) {
            return None;
        }
        if self.path.is_empty() && suffix.is_empty() {
            return Some(Invocation::Parameter(self.position));
        }
        let mut path = Vec::with_capacity(self.path.len() + suffix.len());
        path.extend_from_slice(&self.path);
        path.extend_from_slice(suffix);
        Some(Invocation::ProjectedParameter {
            parameter: self.position,
            path,
        })
    }
}
pub(super) struct Use {
    /// The caller's callable formals the invoked value may be.
    pub(super) selected_parameters: Vec<FormalSelection>,
}

// Inline-1 storage so single-formal slots avoid a Vec heap allocation.
#[derive(Default)]
enum SlotSelections {
    #[default]
    Empty,
    One(FormalSelection),
    Many(Vec<FormalSelection>),
}

impl SlotSelections {
    fn from_vec(mut items: Vec<FormalSelection>) -> Self {
        match items.len() {
            0 => Self::Empty,
            1 => Self::One(items.pop().expect("len == 1")),
            _ => Self::Many(items),
        }
    }

    fn as_slice(&self) -> &[FormalSelection] {
        match self {
            Self::Empty => &[],
            Self::One(item) => std::slice::from_ref(item),
            Self::Many(items) => items.as_slice(),
        }
    }

    fn clear(&mut self) {
        *self = Self::Empty;
    }
}

pub(super) struct CallCollector<'a> {
    pub(super) services: Vec<ServiceReachId>,
    pub(super) sites: Vec<Use>,
    // Which caller parameters supplied the value now in each slot: one, or
    // each formal a `match` joined there. Empty when another value may be
    // there.
    parameters: Vec<SlotSelections>,
    records: &'a IdTable<semantic_vocabulary::StructuralTypeId, RecordType>,
    callables: &'a crate::callables::CallableNamespace,
}

impl<'a> CallCollector<'a> {
    pub(super) fn for_body(
        id: MachineId,
        signature: &Signature,
        body: &'a Body,
        records: &'a IdTable<semantic_vocabulary::StructuralTypeId, RecordType>,
        callables: &'a crate::callables::CallableNamespace,
    ) -> Checked<Self> {
        let mut collector = Self {
            services: Vec::new(),
            sites: Vec::new(),
            parameters: Vec::new(),
            records,
            callables,
        };
        for (slot, value_type) in signature.parameters.iter().enumerate() {
            if matches!(
                value_type,
                ValueType::Scalar(semantic_vocabulary::ScalarType::Callable(_), _)
                    | ValueType::Record(..)
            ) && let Some(position) = signature.runtime_parameter_position(slot)
                && slot < body.slots.len()
            {
                if collector.parameters.is_empty() {
                    collector
                        .parameters
                        .resize_with(body.slots.len(), SlotSelections::default);
                }
                collector.parameters[slot] = SlotSelections::One(FormalSelection {
                    position: u32::try_from(position)
                        .map_err(|_| foreign(id, "invocation parameter coordinate overflow"))?,
                    path: Vec::new(),
                    borrows: 0,
                });
            }
        }
        for statement in body.statements.iter() {
            collect_statement(statement, &mut collector);
            // Evaluate the right-hand side against the old binding before replacing it.
            match statement {
                Statement::Observe { slot, value, .. }
                | Statement::Bind { slot, value }
                | Statement::Store {
                    destination:
                        Expression {
                            kind: E::Slot(slot),
                            ..
                        },
                    value,
                    ..
                } => {
                    if *slot >= body.slots.len() {
                        return Err(foreign(id, "binding names no body slot"));
                    }
                    if !collector.parameters.is_empty() {
                        let parameter = SlotSelections::from_vec(collector.parameters(value));
                        collector.parameters[*slot] = parameter;
                    }
                }
                Statement::AssemblyRegister { .. }
                | Statement::RegisterAccess { .. }
                | Statement::GlobalDescriptorTable { .. }
                | Statement::FxState { .. }
                | Statement::PrivilegeExit { .. }
                | Statement::AssemblyGraph { .. }
                | Statement::CaptureReference { .. }
                | Statement::Witness { .. }
                | Statement::Declare { .. }
                | Statement::Decompose { .. }
                | Statement::ProveCase { .. }
                | Statement::Store { .. }
                | Statement::Evaluate { .. }
                | Statement::Dispatch { .. }
                | Statement::Arm { .. } => {}
            }
        }
        Ok(collector)
    }

    /// The caller's formals `expression` may be, or none when some value it
    /// may be came from elsewhere. A value `match` may be any of its arms,
    /// and a named machine is no formal: invoking it enters only what its
    /// callable type permits.
    pub(super) fn parameters(&self, expression: &Expression) -> Vec<FormalSelection> {
        if self.parameters.is_empty() {
            return Vec::new();
        }
        let mut found = Vec::new();
        if self.traced(expression, &mut found) {
            if found.len() > 1 {
                if !found.is_sorted() {
                    found.sort_unstable();
                }
                found.dedup();
            }
            found
        } else {
            Vec::new()
        }
    }

    fn traced(&self, expression: &Expression, found: &mut Vec<FormalSelection>) -> bool {
        use semantic_vocabulary::InvocationPathSegment as Step;
        match &expression.kind {
            E::Match { arms, default, .. } => {
                arms.iter().all(|(_, arm)| self.traced(arm, found))
                    && default
                        .as_deref()
                        .is_none_or(|default| self.traced(default, found))
            }
            E::Block {
                statements,
                value: Some(value),
            } if statements.is_empty() => self.traced(value, found),
            E::Field { base, field } | E::Payload { base, field, .. } => {
                let Some(ValueType::Record(record, _, _)) = base.result.as_ref() else {
                    return false;
                };
                let Some(record) = self.records.get(*record) else {
                    return false;
                };
                let cut = found.len();
                if !self.traced(base, found) {
                    return false;
                }
                let (case, fields) = match (&record.shape, &expression.kind) {
                    (StorageShape::Record(fields), E::Field { .. }) => (None, fields),
                    (StorageShape::Sum(cases), E::Payload { case, .. }) => {
                        let Some(case) = cases.get(*case) else {
                            return false;
                        };
                        (Some(case), &case.fields)
                    }
                    _ => return false,
                };
                let Some(field) = fields.get(*field) else {
                    return false;
                };
                for selection in &mut found[cut..] {
                    if selection.borrows != 0 {
                        return false;
                    }
                    if let Some(case) = case {
                        selection.path.push(Step::Case(Arc::clone(&case.identity)));
                    }
                    selection
                        .path
                        .push(Step::Field(Arc::clone(&field.identity)));
                }
                true
            }
            E::Referent(base) => {
                let cut = found.len();
                if !self.traced(base, found) {
                    return false;
                }
                for selection in &mut found[cut..] {
                    if selection.borrows != 0 {
                        selection.borrows -= 1;
                    } else {
                        selection.path.push(Step::Referent);
                    }
                }
                true
            }
            E::Index { base, index, .. } => {
                let is_fixed_array = matches!(
                    base.result.as_ref(),
                    Some(ValueType::Record(id, _, _))
                        if matches!(
                            self.records.get(*id).map(|record| &record.shape),
                            Some(StorageShape::FixedArray { .. })
                        )
                );
                let step = if is_fixed_array
                    && let E::Integer(index) = &index.kind
                    && let Ok(index) = match index {
                        semantic_vocabulary::IntegerValue::Unsigned(value) => u64::try_from(*value),
                        semantic_vocabulary::IntegerValue::Signed(value) => u64::try_from(*value),
                    } {
                    Step::FixedIndex(index)
                } else {
                    Step::Element
                };
                let cut = found.len();
                if !self.traced(base, found) {
                    return false;
                }
                for selection in &mut found[cut..] {
                    if selection.borrows != 0 {
                        return false;
                    }
                    selection.path.push(step.clone());
                }
                true
            }
            E::Borrow { place, .. } => {
                let cut = found.len();
                if !self.traced(place, found) {
                    return false;
                }
                for selection in &mut found[cut..] {
                    selection.borrows += 1;
                }
                true
            }
            E::MachineValue { .. } => true,
            E::Requalify(value) => self.traced(value, found),
            _ => match Self::slot(expression).and_then(|slot| self.parameters.get(slot)) {
                Some(parameters) if !parameters.as_slice().is_empty() => {
                    found.extend_from_slice(parameters.as_slice());
                    true
                }
                _ => false,
            },
        }
    }

    fn slot(expression: &Expression) -> Option<usize> {
        match &expression.kind {
            E::Slot(slot) => Some(*slot),
            E::Requalify(value) => Self::slot(value),
            _ => None,
        }
    }
}

fn collect_statement<'a>(statement: &'a Statement, calls: &mut CallCollector<'a>) {
    match statement {
        Statement::RegisterAccess {
            inputs,
            source_service,
            ..
        } => {
            if let Some(service) = source_service {
                union_services(&mut calls.services, &[*service]);
            }
            for input in inputs.iter() {
                collect_expression(input, calls);
            }
        }
        Statement::GlobalDescriptorTable {
            operand,
            source_service,
            ..
        } => {
            union_services(&mut calls.services, &[*source_service]);
            collect_expression(operand, calls);
        }
        Statement::FxState { operand, .. } => {
            collect_expression(operand, calls);
        }
        Statement::PrivilegeExit {
            operands,
            frame,
            restored_registers,
            source_machine_control,
            source_interrupt_control,
            ..
        } => {
            union_services(
                &mut calls.services,
                &[*source_machine_control, *source_interrupt_control],
            );
            for operand in operands.iter() {
                collect_expression(operand, calls);
            }
            if let Some((frame_expr, _)) = frame {
                collect_expression(frame_expr, calls);
            }
            if let Some((regs_expr, _)) = restored_registers {
                collect_expression(regs_expr, calls);
            }
        }
        Statement::Observe { value, .. }
        | Statement::Bind { value, .. }
        | Statement::Evaluate {
            expression: value, ..
        }
        | Statement::Decompose { subject: value }
        | Statement::ProveCase { subject: value, .. } => collect_expression(value, calls),
        Statement::Store {
            destination, value, ..
        } => {
            collect_expression(destination, calls);
            collect_expression(value, calls);
        }
        // Capturing an existing reference aliases its already evaluated
        // binding; its initializer's calls were charged at that earlier Bind.
        Statement::CaptureReference { .. } => {}
        Statement::Witness { .. }
        | Statement::AssemblyRegister { .. }
        | Statement::Declare { .. } => {}
        Statement::AssemblyGraph { blocks, .. } => {
            for block in blocks.iter() {
                for statement in block.statements.iter() {
                    collect_statement(statement, calls);
                }
            }
        }
        Statement::Dispatch {
            subject,
            arms,
            default,
            ..
        } => {
            collect_expression(subject, calls);
            for (selector, target, _) in arms.iter() {
                if let Some(condition) = selector.condition.as_deref() {
                    collect_expression(condition, calls);
                }
                collect_target(target, calls);
            }
            if let Some((target, _)) = default {
                collect_target(target, calls);
            }
        }
        Statement::Arm { guard, target, .. } => {
            if let Some(guard) = guard.condition() {
                collect_expression(guard, calls);
            }
            collect_target(target, calls);
        }
    }
}
fn collect_target<'a>(target: &'a Target, calls: &mut CallCollector<'a>) {
    if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
        collect_expression(value, calls);
    }
}
fn collect_expression<'a>(expression: &'a Expression, calls: &mut CallCollector<'a>) {
    match &expression.kind {
        E::TheoremApplication { .. } => {}
        E::Block {
            statements, value, ..
        } => {
            for statement in statements.iter() {
                collect_statement(statement, calls);
            }
            if let Some(value) = value {
                collect_expression(value, calls);
            }
        }
        E::Call {
            callee, arguments, ..
        } => {
            let selected_parameters = if let CallTarget::Selected { callable, contract } = callee {
                let mut parameters = calls.parameters(callable);
                if let Some(row) = calls.callables.contracts.get(*contract) {
                    for entry in &row.envelope.invocations {
                        if let Invocation::ProjectedParameter { parameter, path } = entry
                            && let Some(argument) = arguments.get(*parameter as usize)
                        {
                            for actual in calls.parameters(argument) {
                                if let Some(Invocation::ProjectedParameter { parameter, path }) =
                                    actual.invocation(
                                        path,
                                        row.signature.borrowed(*parameter as usize).is_some(),
                                    )
                                {
                                    parameters.push(FormalSelection {
                                        position: parameter,
                                        path,
                                        borrows: 0,
                                    });
                                }
                            }
                        }
                    }
                }
                collect_expression(callable, calls);
                parameters
            } else {
                Vec::new()
            };
            for argument in arguments.iter() {
                collect_expression(argument, calls);
            }
            calls.sites.push(Use {
                selected_parameters,
            });
        }
        E::NativeBorrow {
            services,
            operand,
            element_count,
            ..
        } => {
            union_services(&mut calls.services, services);
            collect_expression(operand, calls);
            if let Some(count) = element_count {
                collect_expression(count, calls);
            }
        }
        E::EstablishActivationClaim {
            committed: operand, ..
        }
        | E::ReleaseActivationClaim { claim: operand } => collect_expression(operand, calls),
        E::RegisterAccess {
            inputs,
            source_service,
            ..
        } => {
            if let Some(service) = source_service {
                union_services(&mut calls.services, &[*service]);
            }
            for input in inputs.iter() {
                collect_expression(input, calls);
            }
        }
        E::DescriptorControl(operation) => {
            union_services(&mut calls.services, &[operation.source_service()]);
            for (input, mutates) in operation.inputs() {
                collect_expression(input, calls);
                if mutates
                    && let Some(slot) = CallCollector::slot(input)
                    && let Some(binding) = calls.parameters.get_mut(slot)
                {
                    binding.clear();
                }
            }
        }
        E::OwnedTemporary { value: base, .. }
        | E::Field { base, .. }
        | E::CollectionView { base, .. }
        | E::CollectionFixedArray { base, .. }
        | E::StorageLocation { place: base, .. }
        | E::CollectionMeasure { base, .. }
        | E::ByteSequencePredicate { base, .. }
        | E::Establish { operand: base, .. }
        | E::RequireValueIndices { operand: base, .. }
        | E::Payload { base, .. }
        | E::IsCase { subject: base, .. }
        | E::Not(base)
        | E::BitwiseNot(base)
        | E::Cast(base)
        | E::Requalify(base)
        | E::ScalarClassify(base)
        | E::ScalarDeclassify { value: base, .. }
        | E::ReclassifyStorage(base)
        | E::Referent(base) => collect_expression(base, calls),
        E::ScalarSelect {
            condition,
            when_true,
            when_false,
        } => {
            collect_expression(condition, calls);
            collect_expression(when_true, calls);
            collect_expression(when_false, calls);
        }
        E::Borrow { place, access, .. } | E::EstablishAccessReference { place, access, .. } => {
            collect_expression(place, calls);
            // An exclusive borrower can replace the callback before its next read.
            if access.is_exclusive()
                && let Some(slot) = CallCollector::slot(place)
                && let Some(binding) = calls.parameters.get_mut(slot)
            {
                binding.clear();
            }
        }
        E::Record { fields, .. } | E::Case { fields, .. } => {
            for (_, field) in fields.iter() {
                collect_expression(field, calls);
            }
        }
        E::Match {
            subjects,
            arms,
            default,
        } => {
            for subject in subjects.iter() {
                collect_expression(&subject.value, calls);
            }
            for (selector, arm) in arms.iter() {
                if let Some(pattern) = selector.test() {
                    collect_expression(pattern, calls);
                }
                collect_expression(arm, calls);
            }
            if let Some(default) = default {
                collect_expression(default, calls);
            }
        }
        E::TestMembership {
            subject: left,
            predicate: right,
            ..
        }
        | E::Strict { left, right, .. }
        | E::ShortCircuit { left, right, .. } => {
            collect_expression(left, calls);
            collect_expression(right, calls);
        }
        E::CpuHint {
            operands: elements, ..
        }
        | E::PackedInteger {
            operands: elements, ..
        }
        | E::Array { elements } => {
            for element in elements.iter() {
                collect_expression(element, calls);
            }
        }
        E::IntegerBitOp { operand, .. } => collect_expression(operand, calls),
        E::CollectionSubslice {
            base, start, end, ..
        } => {
            collect_expression(base, calls);
            if let Some(start) = start {
                collect_expression(start, calls);
            }
            if let Some(end) = end {
                collect_expression(end, calls);
            }
        }
        E::Index { base, index, .. }
        | E::ByteElement { base, index, .. }
        | E::ByteWordLoad { base, index, .. } => {
            collect_expression(base, calls);
            collect_expression(index, calls);
        }
        E::ByteWordStore {
            base, index, value, ..
        } => {
            collect_expression(base, calls);
            collect_expression(index, calls);
            collect_expression(value, calls);
        }
        E::Atomic(operation) => {
            for operand in operation.inputs() {
                collect_expression(operand, calls);
            }
        }
        E::SavedSubject(_)
        | E::Zero
        | E::Float(_)
        | E::ScalarApplication { .. }
        | E::ByteLiteral(_)
        | E::Integer(_)
        | E::WideInteger(_)
        | E::CpuSupports(_)
        | E::Boolean(_)
        | E::Slot(_)
        | E::MachineValue { .. }
        | E::NativeCodeLayout { .. }
        | E::MachineAddress { .. } => {}
    }
}
