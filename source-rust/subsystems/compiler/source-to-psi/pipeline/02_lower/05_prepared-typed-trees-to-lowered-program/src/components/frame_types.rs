//! Frame-owned structural types for folded cyclic components.
//!
//! When a cyclic component folds member `M` into frame `F`, every
//! `ArrayExtent::Parameter` and record `requires` clause inside `F` must name
//! `F`'s own scalar inputs. This module maps each `M`-owned structural type
//! (whose symbolic inputs are forwarded invariants of the component) to its
//! `F`-owned counterpart, and rebinds `M`'s signature and body for lowering
//! inside `F`.

use std::borrow::Cow;

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerMathTerm, MachineId, Proposition, StructuralCaseId,
    StructuralCaseSubject, StructuralFieldId, StructuralTypeId,
};

use crate::body::{
    AppliedHead, ArmGuard, AtomicOperation, Body, CallTarget, CaseSelector,
    DescriptorControlOperation, Expression, ExpressionKind, Ranking, Selector, Signature,
    Statement, Target, ValueIndexExpectation, ValueType,
};

#[derive(Default)]
pub(crate) struct FrameTypeMap {
    pub(crate) types: Vec<(StructuralTypeId, StructuralTypeId)>,
    pub(crate) fields: Vec<(StructuralFieldId, StructuralFieldId)>,
    pub(crate) cases: Vec<(StructuralCaseId, StructuralCaseId)>,
}

fn map_insert<K: Copy + Ord, V>(table: &mut Vec<(K, V)>, key: K, value: V) {
    if let Some(last) = table.last_mut() {
        match last.0.cmp(&key) {
            std::cmp::Ordering::Less => {
                table.push((key, value));
                return;
            }
            std::cmp::Ordering::Equal => {
                last.1 = value;
                return;
            }
            std::cmp::Ordering::Greater => {}
        }
    }
    match table.binary_search_by_key(&key, |(existing, _)| *existing) {
        Ok(slot) => table[slot].1 = value,
        Err(slot) => table.insert(slot, (key, value)),
    }
}

fn map_get<K: Copy + Ord, V: Copy>(table: &[(K, V)], key: K) -> Option<V> {
    table
        .binary_search_by_key(&key, |(existing, _)| *existing)
        .ok()
        .map(|slot| table[slot].1)
}

impl FrameTypeMap {
    pub(crate) fn is_empty(&self) -> bool {
        self.types.is_empty() && self.fields.is_empty() && self.cases.is_empty()
    }

    pub(crate) fn insert_type(&mut self, from: StructuralTypeId, to: StructuralTypeId) {
        map_insert(&mut self.types, from, to);
    }

    pub(crate) fn insert_field(&mut self, from: StructuralFieldId, to: StructuralFieldId) {
        map_insert(&mut self.fields, from, to);
    }

    pub(crate) fn insert_case(&mut self, from: StructuralCaseId, to: StructuralCaseId) {
        map_insert(&mut self.cases, from, to);
    }

    pub(crate) fn mapped_type(&self, ty: StructuralTypeId) -> Option<StructuralTypeId> {
        map_get(&self.types, ty)
    }

    pub(crate) fn structural_type(&self, ty: StructuralTypeId) -> StructuralTypeId {
        self.mapped_type(ty).unwrap_or(ty)
    }

    pub(crate) fn field(&self, id: StructuralFieldId) -> StructuralFieldId {
        map_get(&self.fields, id).unwrap_or(id)
    }

    pub(crate) fn case(&self, id: StructuralCaseId) -> StructuralCaseId {
        map_get(&self.cases, id).unwrap_or(id)
    }

    fn value_type(&self, ty: ValueType) -> ValueType {
        match ty {
            ValueType::Record(record, qualification, regions) => {
                ValueType::Record(self.structural_type(record), qualification, regions)
            }
            other => other,
        }
    }

    fn path_changes(&self, path: &[CanonicalStructuralPathSegment]) -> bool {
        path.iter().any(|segment| match segment {
            CanonicalStructuralPathSegment::Field(id) => self.field(*id) != *id,
            CanonicalStructuralPathSegment::Case(id) => self.case(*id) != *id,
            _ => false,
        })
    }

    fn rebind_path(&self, path: &mut [CanonicalStructuralPathSegment]) {
        for segment in path {
            match segment {
                CanonicalStructuralPathSegment::Field(id) => *id = self.field(*id),
                CanonicalStructuralPathSegment::Case(id) => *id = self.case(*id),
                _ => {}
            }
        }
    }

    pub(crate) fn rebind_proposition(&self, clause: &mut Proposition) {
        if self.fields.is_empty() && self.cases.is_empty() {
            return;
        }
        if let Proposition::StructuralCaseMembership { subject, case } = clause {
            if self.path_changes(subject.path()) {
                let mut path = subject.path().to_vec();
                self.rebind_path(&mut path);
                *subject = StructuralCaseSubject::new(subject.root(), path);
            }
            *case = self.case(*case);
            return;
        }
        let mut clauses = vec![clause];
        let mut terms = Vec::new();
        let mut math = Vec::new();
        while let Some(clause) = clauses.pop() {
            match clause {
                Proposition::Equal(left, right)
                | Proposition::LessThan(left, right)
                | Proposition::LessOrEqual(left, right)
                | Proposition::ScalarIeeeFloatComparison { left, right, .. } => {
                    terms.extend([left, right]);
                }
                Proposition::IntegerMathEqual(left, right)
                | Proposition::IntegerMathLessThan(left, right)
                | Proposition::IntegerMathLessOrEqual(left, right) => {
                    math.extend([left, right]);
                }
                Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
                    clauses.extend(children);
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    clauses.extend([premise.as_mut(), conclusion.as_mut()]);
                }
                Proposition::StructuralCaseMembership { subject, case } => {
                    if self.path_changes(subject.path()) {
                        let mut path = subject.path().to_vec();
                        self.rebind_path(&mut path);
                        *subject = StructuralCaseSubject::new(subject.root(), path);
                    }
                    *case = self.case(*case);
                }
                _ => {}
            }
        }
        while let Some(term) = math.pop() {
            if let IntegerMathTerm::Embed(scalar) = term {
                terms.push(scalar.as_mut());
            } else {
                math.extend(term.operands_mut());
            }
        }
        while let Some(term) = terms.pop() {
            match term {
                semantic_vocabulary::scalar_term_predicate_quint_pattern!(path: current, ..) => {
                    self.rebind_path(current);
                }
                _ => terms.extend(term.operands_mut()),
            }
        }
    }

    fn rebind_signature(&self, signature: &Signature) -> Signature {
        let mut out = signature.clone();
        for parameter in &mut out.parameters {
            *parameter = self.value_type(*parameter);
        }
        if let Some(result) = &mut out.result {
            *result = self.value_type(*result);
        }
        for clause in &mut out.requires {
            self.rebind_proposition(clause);
        }
        for clause in &mut out.ensures {
            self.rebind_proposition(clause);
        }
        if let Some(ranking) = &mut out.ranking {
            self.rebind_ranking(ranking);
        }
        out
    }

    fn rebind_ranking(&self, ranking: &mut Ranking) {
        for measure in &mut ranking.measures {
            self.rebind_expression(measure);
        }
        for bound in &mut ranking.fixed_bounds {
            self.rebind_expression(bound);
        }
        if let Some(range) = &mut ranking.range {
            self.rebind_expression(&mut range.lower);
            self.rebind_expression(&mut range.upper);
        }
    }

    fn rebind_body(&self, body: &Body) -> Body {
        let mut out = body.clone();
        for slot in &mut out.slots {
            *slot = self.value_type(*slot);
        }
        for statement in &mut out.statements {
            self.rebind_statement(statement);
        }
        out
    }

    fn rebind_statement(&self, statement: &mut Statement) {
        match statement {
            Statement::AssemblyRegister { .. }
            | Statement::CaptureReference { .. }
            | Statement::Declare { .. } => {}
            Statement::RegisterAccess { inputs, .. } => {
                for input in inputs {
                    self.rebind_expression(input);
                }
            }
            Statement::GlobalDescriptorTable { operand, .. }
            | Statement::FxState { operand, .. } => {
                self.rebind_expression(operand);
            }
            Statement::PrivilegeExit {
                operands,
                frame,
                restored_registers,
                ..
            } => {
                for operand in operands {
                    self.rebind_expression(operand);
                }
                if let Some((frame_expr, _)) = frame {
                    self.rebind_expression(frame_expr);
                }
                if let Some((regs_expr, _)) = restored_registers {
                    self.rebind_expression(regs_expr);
                }
            }
            Statement::AssemblyAdjacent { requires, .. } => {
                for clause in requires {
                    self.rebind_proposition(clause);
                }
            }
            Statement::AssemblyGraph { blocks, .. } => {
                for block in blocks {
                    for clause in &mut block.requires {
                        self.rebind_proposition(clause);
                    }
                    for statement in &mut block.statements {
                        self.rebind_statement(statement);
                    }
                    for clause in &mut block.ensures {
                        self.rebind_proposition(clause);
                    }
                }
            }
            Statement::Bind { value, .. }
            | Statement::Observe { value, .. }
            | Statement::Witness { term: value, .. } => {
                self.rebind_expression(value);
            }
            Statement::Decompose { subject } | Statement::ProveCase { subject, .. } => {
                self.rebind_expression(subject)
            }
            Statement::Store {
                destination, value, ..
            } => {
                self.rebind_expression(destination);
                self.rebind_expression(value);
            }
            Statement::Evaluate { expression, .. } => self.rebind_expression(expression),
            Statement::Dispatch {
                subject,
                arms,
                default,
                ..
            } => {
                self.rebind_expression(subject);
                for (selector, target, _) in arms {
                    self.rebind_case_selector(selector);
                    self.rebind_target(target);
                }
                if let Some((target, _)) = default {
                    self.rebind_target(target);
                }
            }
            Statement::Arm { guard, target, .. } => {
                match guard {
                    ArmGuard::Always => {}
                    ArmGuard::When(condition) | ArmGuard::Final(condition) => {
                        self.rebind_expression(condition);
                    }
                }
                self.rebind_target(target);
            }
        }
    }

    fn rebind_case_selector(&self, selector: &mut CaseSelector) {
        if let Some(condition) = &mut selector.condition {
            self.rebind_expression(condition);
        }
    }

    fn rebind_target(&self, target: &mut Target) {
        match target {
            Target::AssemblyReturn(_, expression) | Target::Value(expression) => {
                self.rebind_expression(expression);
            }
            Target::Unit | Target::Crash(_) => {}
        }
    }

    fn rebind_expression(&self, expression: &mut Expression) {
        if let Some(result) = &mut expression.result {
            *result = self.value_type(*result);
        }
        match &mut expression.kind {
            ExpressionKind::Atomic(operation) => match operation {
                AtomicOperation::Access(access) => {
                    self.rebind_expression(&mut access.place);
                    for operand in &mut access.operands {
                        self.rebind_expression(operand);
                    }
                }
                AtomicOperation::Fence(_) => {}
            },
            ExpressionKind::RegisterAccess { inputs, .. } => {
                for input in inputs {
                    self.rebind_expression(input);
                }
            }
            ExpressionKind::DescriptorControl(operation) => match operation {
                DescriptorControlOperation::ReadTaskRegister { .. }
                | DescriptorControlOperation::ReadSegmentSelector { .. } => {}
                DescriptorControlOperation::ReloadSegmentDescriptors {
                    gdt,
                    selector,
                    scratch,
                    ..
                } => {
                    self.rebind_expression(gdt);
                    self.rebind_expression(selector);
                    self.rebind_expression(scratch);
                }
                DescriptorControlOperation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    selector,
                    scratch,
                    ..
                } => {
                    self.rebind_expression(gdt);
                    self.rebind_expression(task_state);
                    self.rebind_expression(selector);
                    self.rebind_expression(scratch);
                }
            },
            ExpressionKind::Applied {
                head, arguments, ..
            } => {
                match head {
                    AppliedHead::Type(ty) => *ty = self.value_type(*ty),
                    AppliedHead::Project(ty) => *ty = self.structural_type(*ty),
                    AppliedHead::Parameter(_) | AppliedHead::Machine(_) => {}
                }
                for argument in arguments {
                    self.rebind_expression(argument);
                }
            }
            ExpressionKind::TheoremApplication {
                arguments,
                fields,
                sums,
                ..
            } => {
                for argument in arguments {
                    self.rebind_expression(argument);
                }
                for path in fields {
                    self.rebind_path(path);
                }
                for sum in sums {
                    self.rebind_expression(sum);
                }
            }
            ExpressionKind::SavedSubject(_)
            | ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::CpuSupports(_)
            | ExpressionKind::Boolean(_)
            | ExpressionKind::Zero
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::NativeCodeLayout { .. }
            | ExpressionKind::MachineAddress { .. }
            | ExpressionKind::ByteLiteral(_)
            | ExpressionKind::ErasedApplication(_)
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::Slot(_) => {}
            ExpressionKind::TestMembership {
                subject, predicate, ..
            } => {
                self.rebind_expression(subject);
                self.rebind_expression(predicate);
            }
            ExpressionKind::StorageLocation {
                place,
                first_element,
                ..
            } => {
                self.rebind_expression(place);
                if let Some(first) = first_element {
                    *first = self.structural_type(*first);
                }
            }
            ExpressionKind::NativeBorrow {
                operand,
                element_count,
                ..
            } => {
                self.rebind_expression(operand);
                if let Some(count) = element_count {
                    self.rebind_expression(count);
                }
            }
            ExpressionKind::CollectionMeasure { base, .. }
            | ExpressionKind::ByteSequencePredicate { base, .. }
            | ExpressionKind::CollectionFixedArray { base, .. }
            | ExpressionKind::Field { base, .. }
            | ExpressionKind::Payload { base, .. }
            | ExpressionKind::IsCase { subject: base, .. }
            | ExpressionKind::Not(base)
            | ExpressionKind::BitwiseNot(base)
            | ExpressionKind::Cast(base)
            | ExpressionKind::Requalify(base)
            | ExpressionKind::Referent(base)
            | ExpressionKind::EstablishActivationClaim {
                committed: base, ..
            }
            | ExpressionKind::ReleaseActivationClaim { claim: base }
            | ExpressionKind::EstablishAccessReference { place: base, .. } => {
                self.rebind_expression(base);
            }

            ExpressionKind::Borrow { place, window, .. } => {
                self.rebind_expression(place);
                if let Some(crate::body::BorrowWindow::Runtime { start, end }) = window {
                    self.rebind_expression(start);
                    self.rebind_expression(end);
                }
            }
            ExpressionKind::CpuHint { operands, .. }
            | ExpressionKind::PackedInteger { operands, .. } => {
                for operand in operands {
                    self.rebind_expression(operand);
                }
            }
            ExpressionKind::IntegerBitOp { operand, .. } => {
                self.rebind_expression(operand);
            }
            ExpressionKind::ByteElement {
                base,
                index,
                element,
                ..
            } => {
                self.rebind_expression(base);
                self.rebind_expression(index);
                *element = self.structural_type(*element);
            }
            ExpressionKind::ByteWordLoad { base, index, .. } => {
                self.rebind_expression(base);
                self.rebind_expression(index);
            }
            ExpressionKind::ByteWordStore {
                base, index, value, ..
            } => {
                self.rebind_expression(base);
                self.rebind_expression(index);
                self.rebind_expression(value);
            }
            ExpressionKind::CollectionSubslice {
                base, start, end, ..
            } => {
                self.rebind_expression(base);
                if let Some(start) = start {
                    self.rebind_expression(start);
                }
                if let Some(end) = end {
                    self.rebind_expression(end);
                }
            }
            ExpressionKind::CollectionView { base, element, .. } => {
                self.rebind_expression(base);
                *element = self.structural_type(*element);
            }
            ExpressionKind::Array { elements } => {
                for element in elements {
                    self.rebind_expression(element);
                }
            }
            ExpressionKind::Index { base, index, .. } => {
                self.rebind_expression(base);
                self.rebind_expression(index);
            }
            ExpressionKind::OwnedTemporary {
                value, scalar_home, ..
            } => {
                self.rebind_expression(value);
                if let Some(home) = scalar_home {
                    *home = self.structural_type(*home);
                }
            }
            ExpressionKind::Record {
                package_witnesses,
                fields,
                erased,
                ..
            } => {
                for witness in package_witnesses {
                    *witness = self.structural_type(*witness);
                }
                for (_, value) in fields {
                    self.rebind_expression(value);
                }
                for (id, value) in erased {
                    *id = self.field(*id);
                    self.rebind_expression(value);
                }
            }
            ExpressionKind::Case { fields, erased, .. } => {
                for (_, value) in fields {
                    self.rebind_expression(value);
                }
                for (id, value) in erased {
                    *id = self.field(*id);
                    self.rebind_expression(value);
                }
            }
            ExpressionKind::Match {
                subjects,
                arms,
                default,
            } => {
                for subject in subjects {
                    self.rebind_expression(&mut subject.value);
                }
                for (selector, arm) in arms {
                    match selector {
                        Selector::Case(case) => self.rebind_case_selector(case),
                        Selector::Value(value) | Selector::Guard(value) => {
                            self.rebind_expression(value);
                        }
                    }
                    self.rebind_expression(arm);
                }
                if let Some(default) = default {
                    self.rebind_expression(default);
                }
            }
            ExpressionKind::Block { statements, value } => {
                for statement in statements {
                    self.rebind_statement(statement);
                }
                if let Some(value) = value {
                    self.rebind_expression(value);
                }
            }
            ExpressionKind::Strict { left, right, .. }
            | ExpressionKind::ShortCircuit { left, right, .. } => {
                self.rebind_expression(left);
                self.rebind_expression(right);
            }
            ExpressionKind::Establish {
                operand, clauses, ..
            } => {
                self.rebind_expression(operand);
                for clause in clauses {
                    self.rebind_proposition(clause);
                }
            }
            ExpressionKind::RequireValueIndices { operand, indices } => {
                self.rebind_expression(operand);
                for (field, expectation) in indices {
                    *field = self.field(*field);
                    if let ValueIndexExpectation::Expression(expression) = expectation {
                        self.rebind_expression(expression);
                    }
                }
            }
            ExpressionKind::Call {
                callee, arguments, ..
            } => {
                if let CallTarget::Selected { callable, .. } = callee {
                    self.rebind_expression(callable);
                }
                for argument in arguments {
                    self.rebind_expression(argument);
                }
            }
        }
    }
}

#[derive(Default)]
pub(crate) struct FoldedFrameTypes {
    frames: Vec<((MachineId, MachineId), FrameTypeMap)>,
}

impl FoldedFrameTypes {
    pub(crate) fn insert(&mut self, frame: MachineId, member: MachineId, map: FrameTypeMap) {
        if !map.is_empty() {
            map_insert(&mut self.frames, (frame, member), map);
        }
    }

    fn map(&self, frame: MachineId, member: MachineId) -> Option<&FrameTypeMap> {
        self.frames
            .iter()
            .find_map(|((f, m), map)| (*f == frame && *m == member).then_some(map))
    }

    pub(crate) fn type_in_frame(
        &self,
        frame: MachineId,
        member: MachineId,
        ty: StructuralTypeId,
    ) -> StructuralTypeId {
        if frame == member {
            return ty;
        }
        self.map(frame, member)
            .map_or(ty, |map| map.structural_type(ty))
    }

    pub(crate) fn rebind_signature<'a>(
        &self,
        frame: MachineId,
        member: MachineId,
        signature: &'a Signature,
    ) -> Cow<'a, Signature> {
        if frame == member {
            return Cow::Borrowed(signature);
        }
        match self.map(frame, member) {
            Some(map) => Cow::Owned(map.rebind_signature(signature)),
            None => Cow::Borrowed(signature),
        }
    }

    pub(crate) fn rebind_body<'a>(
        &self,
        frame: MachineId,
        member: MachineId,
        body: &'a Body,
    ) -> Cow<'a, Body> {
        if frame == member {
            return Cow::Borrowed(body);
        }
        match self.map(frame, member) {
            Some(map) => Cow::Owned(map.rebind_body(body)),
            None => Cow::Borrowed(body),
        }
    }
}
