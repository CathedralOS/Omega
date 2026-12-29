// Rebinds structural types, fields, cases, and propositions from a cyclic
// component member `M` to its enclosing frame `F` so `ArrayExtent::Parameter`
// and record `requires` clauses inside `F` name `F`'s own scalar inputs.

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

const INLINE_ID_MAP_LIMIT: usize = 16;

#[inline]
fn mix_frame_key_u64(raw: u64) -> usize {
    let low_bits = raw & 4_294_967_295u64;
    let high_bits = raw >> 32;
    let mut mixed = raw ^ (low_bits << 17) ^ (high_bits << 23);
    mixed ^= mixed >> 33;
    mixed ^= mixed >> 16;
    mixed as usize
}

pub(crate) trait FrameKeyHash: Copy + Eq {
    fn key_hash(self) -> usize;
}

impl FrameKeyHash for StructuralTypeId {
    fn key_hash(self) -> usize {
        mix_frame_key_u64(self.get())
    }
}

impl FrameKeyHash for StructuralFieldId {
    fn key_hash(self) -> usize {
        mix_frame_key_u64(self.get())
    }
}

impl FrameKeyHash for StructuralCaseId {
    fn key_hash(self) -> usize {
        mix_frame_key_u64(self.get())
    }
}

impl FrameKeyHash for (MachineId, MachineId) {
    fn key_hash(self) -> usize {
        let left = self.0.get();
        let right = self.1.get();
        let right_low = right & 4_294_967_295u64;
        mix_frame_key_u64(left ^ (right_low << 13) ^ (right >> 11))
    }
}

const EMPTY_SLOT: u32 = u32::MAX;

// Small open-addressed map that scans `entries` linearly up to 16 items and
// spills into a power-of-two linear-probing index (`slots`) only when larger.
#[derive(Clone)]
pub(crate) struct SmallIdMap<K, V> {
    entries: Vec<(K, V)>,
    slots: Vec<u32>, // Empty while inline; power-of-two table of `entries` indices (or `EMPTY_SLOT`) after spill.
}

impl<K, V> Default for SmallIdMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<K, V> IntoIterator for SmallIdMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<K: FrameKeyHash, V> SmallIdMap<K, V> {
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn get_ref(&self, key: K) -> Option<&V> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .find_map(|(existing, value)| (*existing == key).then_some(value));
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = key.key_hash() & mask;
        loop {
            let entry_slot = self.slots[slot_index];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            if self.entries[entry_index].0 == key {
                return Some(&self.entries[entry_index].1);
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn insert(&mut self, key: K, value: V) {
        if self.slots.is_empty() {
            for (existing, slot_value) in &mut self.entries {
                if *existing == key {
                    *slot_value = value;
                    return;
                }
            }
            self.entries.push((key, value));
            if self.entries.len() > INLINE_ID_MAP_LIMIT {
                self.rehash(64);
            }
            return;
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = key.key_hash() & mask;
        loop {
            let entry_slot = self.slots[slot_index];
            if entry_slot == EMPTY_SLOT {
                break;
            }
            let entry_index = entry_slot as usize;
            if self.entries[entry_index].0 == key {
                self.entries[entry_index].1 = value;
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }
        let entry_index = self.entries.len();
        self.entries.push((key, value));
        // Rehash at 70% load (`len * 10 >= cap * 7`) using integer math to avoid
        // floating-point conversion and keep linear-probe chains short.
        if self.entries.len() * 10 >= self.slots.len() * 7 {
            self.rehash(self.slots.len() * 2);
        } else {
            let entry_slot = u32::try_from(entry_index).expect("small id map exceeded u32 limit");
            assert!(entry_slot != EMPTY_SLOT, "small id map exceeded u32 limit");
            self.slots[slot_index] = entry_slot;
        }
    }

    fn rehash(&mut self, new_capacity: usize) {
        let mut next_slots = vec![EMPTY_SLOT; new_capacity];
        let mask = new_capacity - 1;
        for (entry_index, (key, _)) in self.entries.iter().enumerate() {
            let entry_slot = u32::try_from(entry_index).expect("small id map exceeded u32 limit");
            assert!(entry_slot != EMPTY_SLOT, "small id map exceeded u32 limit");
            let mut slot_index = key.key_hash() & mask;
            while next_slots[slot_index] != EMPTY_SLOT {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = entry_slot;
        }
        self.slots = next_slots;
    }
}

#[derive(Default)]
pub(crate) struct FrameTypeMap {
    pub(crate) types: SmallIdMap<StructuralTypeId, StructuralTypeId>, // Member type -> frame-owned type.
    pub(crate) fields: SmallIdMap<StructuralFieldId, StructuralFieldId>, // Member field -> frame-owned field.
    pub(crate) cases: SmallIdMap<StructuralCaseId, StructuralCaseId>, // Member sum case -> frame-owned case.
}

impl FrameTypeMap {
    #[cfg(test)]
    pub(crate) fn is_empty(&self) -> bool {
        self.types.is_empty() && self.fields.is_empty() && self.cases.is_empty()
    }

    #[cfg(test)]
    pub(crate) fn insert_type(&mut self, from: StructuralTypeId, to: StructuralTypeId) {
        self.types.insert(from, to);
    }

    pub(crate) fn insert_field(&mut self, from: StructuralFieldId, to: StructuralFieldId) {
        self.fields.insert(from, to);
    }

    pub(crate) fn insert_case(&mut self, from: StructuralCaseId, to: StructuralCaseId) {
        self.cases.insert(from, to);
    }

    pub(crate) fn mapped_type(&self, type_id: StructuralTypeId) -> Option<StructuralTypeId> {
        self.types.get_ref(type_id).copied()
    }

    pub(crate) fn structural_type(&self, type_id: StructuralTypeId) -> StructuralTypeId {
        self.mapped_type(type_id).unwrap_or(type_id)
    }

    pub(crate) fn field(&self, id: StructuralFieldId) -> StructuralFieldId {
        self.fields.get_ref(id).copied().unwrap_or(id)
    }

    pub(crate) fn case(&self, id: StructuralCaseId) -> StructuralCaseId {
        self.cases.get_ref(id).copied().unwrap_or(id)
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
                CanonicalStructuralPathSegment::FixedIndex(_)
                | CanonicalStructuralPathSegment::Referent => {}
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
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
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
        use crate::body::expressions::mutate_arc_slice;
        let mut out = signature.clone();
        mutate_arc_slice(&mut out.parameters, |parameters| {
            for parameter in parameters {
                *parameter = self.value_type(*parameter);
            }
        });
        if let Some(result) = &mut out.result {
            *result = self.value_type(*result);
        }
        mutate_arc_slice(&mut out.requires, |requires| {
            for clause in requires {
                self.rebind_proposition(clause);
            }
        });
        mutate_arc_slice(&mut out.ensures, |ensures| {
            for clause in ensures {
                self.rebind_proposition(clause);
            }
        });
        if let Some(ranking) = &mut out.ranking {
            self.rebind_ranking(ranking);
        }
        out
    }

    fn rebind_ranking(&self, ranking: &mut Ranking) {
        use crate::body::expressions::mutate_arc_slice;
        mutate_arc_slice(&mut ranking.measures, |measures| {
            for measure in measures {
                self.rebind_expression(measure);
            }
        });
        mutate_arc_slice(&mut ranking.fixed_bounds, |bounds| {
            for bound in bounds {
                self.rebind_expression(bound);
            }
        });
        if let Some(range) = &mut ranking.range {
            let range = std::sync::Arc::make_mut(range);
            self.rebind_expression(&mut range.lower);
            self.rebind_expression(&mut range.upper);
        }
    }

    fn rebind_body(&self, body: &Body) -> Body {
        use crate::body::expressions::mutate_arc_slice;
        let mut out = body.clone();
        mutate_arc_slice(&mut out.slots, |slots| {
            for slot in slots {
                *slot = self.value_type(*slot);
            }
        });
        mutate_arc_slice(&mut out.statements, |statements| {
            for statement in statements {
                self.rebind_statement(statement);
            }
        });
        out
    }

    fn rebind_statement(&self, statement: &mut Statement) {
        use crate::body::expressions::mutate_arc_slice;
        match statement {
            Statement::AssemblyRegister { .. }
            | Statement::CaptureReference { .. }
            | Statement::Declare { .. } => {}
            Statement::RegisterAccess { inputs, .. } => {
                mutate_arc_slice(inputs, |inputs| {
                    for input in inputs {
                        self.rebind_expression(input);
                    }
                });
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
                mutate_arc_slice(operands, |operands| {
                    for operand in operands {
                        self.rebind_expression(operand);
                    }
                });
                if let Some((frame_expr, _)) = frame {
                    self.rebind_expression(frame_expr);
                }
                if let Some((regs_expr, _)) = restored_registers {
                    self.rebind_expression(regs_expr);
                }
            }
            Statement::AssemblyAdjacent { requires, .. } => {
                mutate_arc_slice(requires, |requires| {
                    for clause in requires {
                        self.rebind_proposition(clause);
                    }
                });
            }
            Statement::AssemblyGraph { blocks, .. } => {
                mutate_arc_slice(blocks, |blocks| {
                    for block in blocks {
                        mutate_arc_slice(&mut block.requires, |requires| {
                            for clause in requires {
                                self.rebind_proposition(clause);
                            }
                        });
                        mutate_arc_slice(&mut block.statements, |statements| {
                            for statement in statements {
                                self.rebind_statement(statement);
                            }
                        });
                        mutate_arc_slice(&mut block.ensures, |ensures| {
                            for clause in ensures {
                                self.rebind_proposition(clause);
                            }
                        });
                    }
                });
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
                mutate_arc_slice(arms, |arms| {
                    for (selector, target, _) in arms {
                        self.rebind_case_selector(selector);
                        self.rebind_target(target);
                    }
                });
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
            self.rebind_arc_expression(condition);
        }
    }

    fn rebind_arc_expression(&self, expression: &mut std::sync::Arc<Expression>) {
        self.rebind_expression(std::sync::Arc::make_mut(expression));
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
        use crate::body::expressions::mutate_arc_slice;
        if let Some(result) = &mut expression.result {
            *result = self.value_type(*result);
        }
        match &mut expression.kind {
            ExpressionKind::Atomic(operation) => match operation {
                AtomicOperation::Access(access) => {
                    self.rebind_arc_expression(&mut access.place);
                    mutate_arc_slice(&mut access.operands, |operands| {
                        for operand in operands {
                            self.rebind_expression(operand);
                        }
                    });
                }
                AtomicOperation::Fence(_) => {}
            },
            ExpressionKind::RegisterAccess { inputs, .. } => {
                mutate_arc_slice(inputs, |inputs| {
                    for input in inputs {
                        self.rebind_expression(input);
                    }
                });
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
                    self.rebind_arc_expression(gdt);
                    self.rebind_arc_expression(selector);
                    self.rebind_arc_expression(scratch);
                }
                DescriptorControlOperation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    selector,
                    scratch,
                    ..
                } => {
                    self.rebind_arc_expression(gdt);
                    self.rebind_arc_expression(task_state);
                    self.rebind_arc_expression(selector);
                    self.rebind_arc_expression(scratch);
                }
            },
            ExpressionKind::Applied {
                head, arguments, ..
            } => {
                match head {
                    AppliedHead::Type(ty) => *ty = self.value_type(*ty),
                    AppliedHead::Project(ty) => *ty = self.structural_type(*ty),
                    AppliedHead::Definition(_)
                    | AppliedHead::Parameter(_)
                    | AppliedHead::Machine(_) => {}
                }
                mutate_arc_slice(arguments, |arguments| {
                    for argument in arguments {
                        self.rebind_expression(argument);
                    }
                });
            }
            ExpressionKind::TheoremApplication {
                arguments,
                fields,
                sums,
                ..
            } => {
                mutate_arc_slice(arguments, |arguments| {
                    for argument in arguments {
                        self.rebind_expression(argument);
                    }
                });
                mutate_arc_slice(fields, |fields| {
                    for path in fields {
                        mutate_arc_slice(path, |path| self.rebind_path(path));
                    }
                });
                mutate_arc_slice(sums, |sums| {
                    for sum in sums {
                        self.rebind_expression(sum);
                    }
                });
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
                self.rebind_arc_expression(subject);
                self.rebind_arc_expression(predicate);
            }
            ExpressionKind::StorageLocation {
                place,
                first_element,
                ..
            } => {
                self.rebind_arc_expression(place);
                if let Some(first) = first_element {
                    *first = self.structural_type(*first);
                }
            }
            ExpressionKind::NativeBorrow {
                operand,
                element_count,
                ..
            } => {
                self.rebind_arc_expression(operand);
                if let Some(count) = element_count {
                    self.rebind_arc_expression(count);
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
                self.rebind_arc_expression(base);
            }

            ExpressionKind::Borrow { place, window, .. } => {
                self.rebind_arc_expression(place);
                if let Some(crate::body::BorrowWindow::Runtime { start, end }) = window {
                    self.rebind_arc_expression(start);
                    self.rebind_arc_expression(end);
                }
            }
            ExpressionKind::CpuHint { operands, .. }
            | ExpressionKind::PackedInteger { operands, .. } => {
                mutate_arc_slice(operands, |operands| {
                    for operand in operands {
                        self.rebind_expression(operand);
                    }
                });
            }
            ExpressionKind::IntegerBitOp { operand, .. } => {
                self.rebind_arc_expression(operand);
            }
            ExpressionKind::ByteElement {
                base,
                index,
                element,
                ..
            } => {
                self.rebind_arc_expression(base);
                self.rebind_arc_expression(index);
                *element = self.structural_type(*element);
            }
            ExpressionKind::ByteWordLoad { base, index, .. } => {
                self.rebind_arc_expression(base);
                self.rebind_arc_expression(index);
            }
            ExpressionKind::ByteWordStore {
                base, index, value, ..
            } => {
                self.rebind_arc_expression(base);
                self.rebind_arc_expression(index);
                self.rebind_arc_expression(value);
            }
            ExpressionKind::CollectionSubslice {
                base, start, end, ..
            } => {
                self.rebind_arc_expression(base);
                if let Some(start) = start {
                    self.rebind_arc_expression(start);
                }
                if let Some(end) = end {
                    self.rebind_arc_expression(end);
                }
            }
            ExpressionKind::CollectionView { base, element, .. } => {
                self.rebind_arc_expression(base);
                *element = self.structural_type(*element);
            }
            ExpressionKind::Array { elements } => {
                mutate_arc_slice(elements, |elements| {
                    for element in elements {
                        self.rebind_expression(element);
                    }
                });
            }
            ExpressionKind::Index { base, index, .. } => {
                self.rebind_arc_expression(base);
                self.rebind_arc_expression(index);
            }
            ExpressionKind::OwnedTemporary {
                value, scalar_home, ..
            } => {
                self.rebind_arc_expression(value);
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
                mutate_arc_slice(package_witnesses, |package_witnesses| {
                    for witness in package_witnesses {
                        *witness = self.structural_type(*witness);
                    }
                });
                mutate_arc_slice(fields, |fields| {
                    for (_, value) in fields {
                        self.rebind_expression(value);
                    }
                });
                mutate_arc_slice(erased, |erased| {
                    for (id, value) in erased {
                        *id = self.field(*id);
                        self.rebind_expression(value);
                    }
                });
            }
            ExpressionKind::Case { fields, erased, .. } => {
                mutate_arc_slice(fields, |fields| {
                    for (_, value) in fields {
                        self.rebind_expression(value);
                    }
                });
                mutate_arc_slice(erased, |erased| {
                    for (id, value) in erased {
                        *id = self.field(*id);
                        self.rebind_expression(value);
                    }
                });
            }
            ExpressionKind::Match {
                subjects,
                arms,
                default,
            } => {
                mutate_arc_slice(subjects, |subjects| {
                    for subject in subjects {
                        self.rebind_expression(&mut subject.value);
                    }
                });
                mutate_arc_slice(arms, |arms| {
                    for (selector, arm) in arms {
                        match selector {
                            Selector::Case(case) => self.rebind_case_selector(case),
                            Selector::Value(value) | Selector::Guard(value) => {
                                self.rebind_expression(value);
                            }
                        }
                        self.rebind_expression(arm);
                    }
                });
                if let Some(default) = default {
                    self.rebind_arc_expression(default);
                }
            }
            ExpressionKind::Block { statements, value } => {
                mutate_arc_slice(statements, |statements| {
                    for statement in statements {
                        self.rebind_statement(statement);
                    }
                });
                if let Some(value) = value {
                    self.rebind_arc_expression(value);
                }
            }
            ExpressionKind::Strict { left, right, .. }
            | ExpressionKind::ShortCircuit { left, right, .. } => {
                self.rebind_arc_expression(left);
                self.rebind_arc_expression(right);
            }
            ExpressionKind::Establish {
                operand, clauses, ..
            } => {
                self.rebind_arc_expression(operand);
                mutate_arc_slice(clauses, |clauses| {
                    for clause in clauses {
                        self.rebind_proposition(clause);
                    }
                });
            }
            ExpressionKind::RequireValueIndices { operand, indices } => {
                self.rebind_arc_expression(operand);
                mutate_arc_slice(indices, |indices| {
                    for (field, expectation) in indices {
                        *field = self.field(*field);
                        if let ValueIndexExpectation::Expression(expression) = expectation {
                            self.rebind_expression(expression);
                        }
                    }
                });
            }
            ExpressionKind::Call {
                callee, arguments, ..
            } => {
                if let CallTarget::Selected { callable, .. } = callee {
                    self.rebind_arc_expression(callable);
                }
                mutate_arc_slice(arguments, |arguments| {
                    for argument in arguments {
                        self.rebind_expression(argument);
                    }
                });
            }
        }
    }
}

#[derive(Default)]
pub(crate) struct FoldedFrameTypes {
    frames: SmallIdMap<(MachineId, MachineId), FrameTypeMap>,
}

impl FoldedFrameTypes {
    #[cfg(test)]
    pub(crate) fn insert(&mut self, frame: MachineId, member: MachineId, map: FrameTypeMap) {
        if !map.is_empty() {
            self.frames.insert((frame, member), map);
        }
    }

    fn map(&self, frame: MachineId, member: MachineId) -> Option<&FrameTypeMap> {
        self.frames.get_ref((frame, member))
    }

    #[cfg(test)]
    pub(crate) fn type_in_frame(
        &self,
        frame: MachineId,
        member: MachineId,
        type_id: StructuralTypeId,
    ) -> StructuralTypeId {
        if frame == member {
            return type_id;
        }
        self.map(frame, member)
            .map_or(type_id, |map| map.structural_type(type_id))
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

#[cfg(test)]
mod tests {
    use super::{FoldedFrameTypes, FrameTypeMap};
    use semantic_vocabulary::{MachineId, StructuralCaseId, StructuralFieldId, StructuralTypeId};

    #[test]
    fn frame_type_map_and_folded_frames_handle_inline_spill_overwrite_and_growth() {
        let mut folded = FoldedFrameTypes::default();
        let frame_id = MachineId::new(1).unwrap();
        for member_raw in (2u64..=80).rev() {
            let member_id = MachineId::new(member_raw).unwrap();
            let mut map = FrameTypeMap::default();
            for item_raw in (1u64..=40).rev() {
                let from_ty = StructuralTypeId::new(item_raw).unwrap();
                let to_ty = StructuralTypeId::new(item_raw + 1000 + member_raw).unwrap();
                map.insert_type(from_ty, to_ty);
                // Overwriting replaces the target cleanly.
                let updated_type = StructuralTypeId::new(item_raw + 2000 + member_raw).unwrap();
                map.insert_type(from_ty, updated_type);
                assert_eq!(map.structural_type(from_ty), updated_type);
            }
            let from_field = StructuralFieldId::new(member_raw).unwrap();
            let to_field = StructuralFieldId::new(member_raw + 500).unwrap();
            map.insert_field(from_field, to_field);
            assert_eq!(map.field(from_field), to_field);

            let from_case = StructuralCaseId::new(member_raw).unwrap();
            let to_case = StructuralCaseId::new(member_raw + 700).unwrap();
            map.insert_case(from_case, to_case);
            assert_eq!(map.case(from_case), to_case);

            folded.insert(frame_id, member_id, map);
        }
        let query_member = MachineId::new(25).unwrap();
        let query_type = StructuralTypeId::new(12).unwrap();
        assert_eq!(
            folded.type_in_frame(frame_id, query_member, query_type),
            StructuralTypeId::new(12 + 2000 + 25).unwrap()
        );
        // Unmapped type falls back to identity.
        let unmapped = StructuralTypeId::new(999).unwrap();
        assert_eq!(
            folded.type_in_frame(frame_id, query_member, unmapped),
            unmapped
        );
    }
}
