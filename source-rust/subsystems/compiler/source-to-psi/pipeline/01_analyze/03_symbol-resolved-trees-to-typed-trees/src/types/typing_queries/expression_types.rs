use super::*;
use crate::source_state::expression::BinaryOperator;

/*
    The declared type of an operand, for the forms whose type is written in a
    declaration or follows from one: a place (a parameter, an annotated local,
    a field or element of one), a cast, and builtin arithmetic over plain
    operands. `None` is "typing does not read this form", never "no domains":
    the caller defers the run. The callable-value query also retains the
    compiler's `old` projection. Exact call returns and common match arm types
    are read below. Unannotated locals are not read here. The checker of the
    lowered form types every expression and re-checks each entry against its operand.
*/
pub(crate) fn declared_expression_type(
    program: &TypedTrees,
    owner: SymbolHandle,
    expression: ExpressionHandle,
) -> Option<TypeReferenceHandle> {
    DeclaredExpressionTypes::default().get(program, owner, expression)
}

const INLINE_EXPRESSION_TYPE_CAPACITY: usize = 8;

#[derive(Clone, Copy)]
struct ExpressionTypeEntry {
    key: (SymbolHandle, ExpressionHandle),
    value: Option<TypeReferenceHandle>,
}

enum ExpressionTypeStorage {
    Inline {
        len: u8,
        entries: [Option<ExpressionTypeEntry>; INLINE_EXPRESSION_TYPE_CAPACITY],
    },
    Table {
        len: usize,
        slots: Vec<Option<ExpressionTypeEntry>>,
    },
}

impl Default for ExpressionTypeStorage {
    fn default() -> Self {
        Self::Inline {
            len: 0,
            entries: [None; INLINE_EXPRESSION_TYPE_CAPACITY],
        }
    }
}

impl ExpressionTypeStorage {
    #[inline]
    fn hash_key(key: (SymbolHandle, ExpressionHandle)) -> usize {
        use std::hash::{Hash, Hasher};
        let mut hasher = arena::IndexHasher::default();
        key.hash(&mut hasher);
        hasher.finish() as usize
    }

    #[inline]
    fn get(&self, key: (SymbolHandle, ExpressionHandle)) -> Option<Option<TypeReferenceHandle>> {
        match self {
            Self::Inline { len, entries } => {
                for entry in entries[..usize::from(*len)].iter().flatten() {
                    if entry.key == key {
                        return Some(entry.value);
                    }
                }
                None
            }
            Self::Table { slots, .. } => {
                let mask = slots.len() - 1;
                let mut index = Self::hash_key(key) & mask;
                while let Some(entry) = slots[index] {
                    if entry.key == key {
                        return Some(entry.value);
                    }
                    index = (index + 1) & mask;
                }
                None
            }
        }
    }

    fn insert_into_slots(
        slots: &mut [Option<ExpressionTypeEntry>],
        key: (SymbolHandle, ExpressionHandle),
        value: Option<TypeReferenceHandle>,
    ) -> bool {
        let mask = slots.len() - 1;
        let mut index = Self::hash_key(key) & mask;
        loop {
            match &mut slots[index] {
                Some(entry) if entry.key == key => {
                    entry.value = value;
                    return false;
                }
                Some(_) => index = (index + 1) & mask,
                slot @ None => {
                    *slot = Some(ExpressionTypeEntry { key, value });
                    return true;
                }
            }
        }
    }

    fn insert(
        &mut self,
        key: (SymbolHandle, ExpressionHandle),
        value: Option<TypeReferenceHandle>,
    ) {
        match self {
            Self::Inline { len, entries } => {
                let count = usize::from(*len);
                for entry in entries[..count].iter_mut().flatten() {
                    if entry.key == key {
                        entry.value = value;
                        return;
                    }
                }
                if count < INLINE_EXPRESSION_TYPE_CAPACITY {
                    entries[count] = Some(ExpressionTypeEntry { key, value });
                    *len += 1;
                    return;
                }
                let mut slots = vec![None; INLINE_EXPRESSION_TYPE_CAPACITY * 4];
                let mut table_len = 0usize;
                for entry in entries.iter().flatten() {
                    if Self::insert_into_slots(&mut slots, entry.key, entry.value) {
                        table_len += 1;
                    }
                }
                if Self::insert_into_slots(&mut slots, key, value) {
                    table_len += 1;
                }
                *self = Self::Table {
                    len: table_len,
                    slots,
                };
            }
            Self::Table { len, slots } => {
                if (*len + 1) * 4 >= slots.len() * 3 {
                    let mut grown = vec![None; slots.len() * 2];
                    for entry in slots.iter().flatten() {
                        Self::insert_into_slots(&mut grown, entry.key, entry.value);
                    }
                    *slots = grown;
                }
                if Self::insert_into_slots(slots, key, value) {
                    *len += 1;
                }
            }
        }
    }
}

/// Per-pass cache so nested operands are typed once per owner.
#[derive(Default)]
pub(crate) struct DeclaredExpressionTypes {
    rows: ExpressionTypeStorage,
}

impl DeclaredExpressionTypes {
    pub(crate) fn get(
        &mut self,
        program: &TypedTrees,
        owner: SymbolHandle,
        expression: ExpressionHandle,
    ) -> Option<TypeReferenceHandle> {
        if let Some(projection) = program.package_projection(expression) {
            return Some(projection.result_type);
        }
        let key = (owner, expression);
        if let Some(result) = self.rows.get(key) {
            return result;
        }
        // Break cycles on malformed expressions by pre-inserting `None`.
        self.rows.insert(key, None);
        let result = self.read(program, owner, expression);
        self.rows.insert(key, result);
        result
    }

    /// Returns a non-generic selected operator's declared return type without
    /// inferring contracts or domain membership.
    pub(super) fn selected_operator_result(
        &mut self,
        program: &TypedTrees,
        owner: SymbolHandle,
        expression: ExpressionHandle,
    ) -> Option<TypeReferenceHandle> {
        let span = program.expression_table.source_span(expression);
        for form in crate::expressions::operator_calls::forms(program, expression)
            .into_iter()
            .flatten()
        {
            let form_operands = form.operands();
            let mut stack_operands = [None; 3];
            let mut heap_operands = Vec::new();
            let operands_slice: &[Option<TypeReferenceHandle>] = if form_operands.len() <= 3 {
                for (slot, operand) in stack_operands.iter_mut().zip(form_operands.iter()) {
                    *slot = if crate::source_state::closed_numeric::has_anonymous_numeric_results(
                        program, *operand,
                    ) {
                        None
                    } else {
                        Some(self.get(program, owner, *operand)?)
                    };
                }
                &stack_operands[..form_operands.len()]
            } else {
                heap_operands.reserve(form_operands.len());
                for operand in form_operands {
                    heap_operands.push(
                        if crate::source_state::closed_numeric::has_anonymous_numeric_results(
                            program, *operand,
                        ) {
                            None
                        } else {
                            Some(self.get(program, owner, *operand)?)
                        },
                    );
                }
                heap_operands.as_slice()
            };
            let Some(target) = crate::expressions::operator_calls::selection_for_operands(
                program,
                owner,
                form,
                operands_slice,
                span,
            )
            .ok()
            .flatten() else {
                continue;
            };
            if !target.arguments.is_empty() {
                return None;
            }
            return target.result_type.filter(|reference| {
                program
                    .type_reference_table
                    .contains_type_reference(*reference)
            });
        }
        None
    }

    /// Selects a non-generic binary operator's declared return type using
    /// precomputed `[left, right]` operand types to avoid redundant lookups.
    fn selected_binary_operator_result(
        program: &TypedTrees,
        owner: SymbolHandle,
        expression: ExpressionHandle,
        operands: &[Option<TypeReferenceHandle>; 2],
    ) -> Option<TypeReferenceHandle> {
        let span = program.expression_table.source_span(expression);
        for form in crate::expressions::operator_calls::forms(program, expression)
            .into_iter()
            .flatten()
        {
            if form.operands().len() != 2 {
                continue;
            }
            let Some(target) = crate::expressions::operator_calls::selection_for_operands(
                program,
                owner,
                form,
                operands.as_slice(),
                span,
            )
            .ok()
            .flatten() else {
                continue;
            };
            if !target.arguments.is_empty() {
                return None;
            }
            return target.result_type.filter(|reference| {
                program
                    .type_reference_table
                    .contains_type_reference(*reference)
            });
        }
        None
    }

    pub(super) fn read(
        &mut self,
        program: &TypedTrees,
        owner: SymbolHandle,
        expression: ExpressionHandle,
    ) -> Option<TypeReferenceHandle> {
        let table = &program.expression_table;
        if !table.expression_is_valid(expression) {
            return None;
        }
        let retained = table.constructed_value_type_reference(expression);
        if program
            .type_reference_table
            .contains_type_reference(retained)
        {
            return Some(retained);
        }
        // Inside a domain declaration, `self` has the domain's target type.
        if matches!(table.expression(expression), ExpressionNode::Name(_))
            && owner.is_valid()
            && program.symbols.symbols().nodes().is_valid(owner)
            && program.symbols.get(owner).kind == SymbolKind::Domain
            && let Some(domain) = program.domain_definition(owner)
            && crate::source_state::domain::domain_subject_reference(program, domain, expression)
        {
            return Some(domain.target_type);
        }
        // A runtime callable's contract fixes its return type before any outer cast.
        if let ExpressionNode::Call(call) = table.expression(expression)
            && let Some(binding) = call.runtime_call
            && program
                .runtime_callable_contracts
                .is_valid(binding.contract)
        {
            let result = program
                .runtime_callable_contracts
                .get(binding.contract)
                .signature
                .return_type;
            return program
                .type_reference_table
                .contains_type_reference(result)
                .then_some(result);
        }
        // A static machine parameter's signature fixes its return type.
        if let ExpressionNode::Call(call) = table.expression(expression)
            && call.static_machine_parameter.is_valid()
            && let Some((_, signature)) =
                program.machine_parameter_signature(call.static_machine_parameter)
        {
            let result = signature.return_type;
            return (program.type_reference_table.contains_type_reference(result)
                && (call.carries_only_positional_arguments()
                    || crate::source_state::domain::index_argument_is_closed(program, result)))
            .then_some(result);
        }
        // For namespace-receiver calls, read the public requirement signature directly.
        if let ExpressionNode::Call(call) = table.expression(expression)
            && call.selects_only_nominal_route()
            && table.expression_is_valid(call.receiver)
            && let Ok(signature) = program.source_call_requirement_signature(
                owner,
                crate::source_state::references::StaticArgumentCall::Expression(expression, call),
            )
        {
            return program
                .type_reference_table
                .contains_type_reference(signature.return_type)
                .then_some(signature.return_type);
        }
        if let ExpressionNode::Call(call) = table.expression(expression)
            && call.selects_only_nominal_route()
            && !call.receiver.is_valid()
            && program
                .symbols
                .symbols()
                .nodes()
                .is_valid(call.target_symbol)
            && program
                .symbols
                .builtin_function_for_symbol(call.target_symbol)
                != Some(symbols::BuiltinFunction::ContentOld)
        {
            let target_kind = program.symbols.get(call.target_symbol).kind;
            let result = match target_kind {
                SymbolKind::State => program
                    .state_by_symbol(call.target_symbol)
                    .map(|state| state.return_type)
                    .or_else(|| {
                        program
                            .trait_machine_signature(call.target_symbol)
                            .map(|(_, signature)| signature.return_type)
                    }),
                SymbolKind::Machine => program
                    .machine_by_symbol(call.target_symbol)
                    .and_then(|machine| {
                        program
                            .machine_states(machine)
                            .first()
                            .map(|state| state.return_type)
                    })
                    .or_else(|| {
                        program
                            .trait_machine_signature(call.target_symbol)
                            .map(|(_, signature)| signature.return_type)
                    }),
                SymbolKind::MathematicalDefinition => program
                    .mathematical_definition_by_symbol(call.target_symbol)
                    .filter(|definition| program.mathematical_types.is_valid(definition.result))
                    .and_then(
                        |definition| match program.mathematical_type(definition.result) {
                            crate::source_state::mathematical::MathematicalType::Ordinary(
                                reference,
                            ) => Some(*reference),
                            _ => None,
                        },
                    ),
                _ => program
                    .trait_machine_signature(call.target_symbol)
                    .map(|(_, signature)| signature.return_type),
            }?;
            // Closed return types need no substitution; direct type-parameter returns
            // read the supplied type argument.
            if program.type_reference_table.contains_type_reference(result)
                && (call.carries_only_positional_arguments()
                    || crate::source_state::domain::index_argument_is_closed(program, result))
            {
                return Some(result);
            }
            if program.type_reference_table.contains_type_reference(result)
                && let TypeReferenceNode::Named { symbol: binder, .. } =
                    program.type_reference_table.type_reference(result)
                && let Some(callee) = match target_kind {
                    SymbolKind::Machine => program.machine_by_symbol(call.target_symbol),
                    SymbolKind::State => program.machine_holding_state(call.target_symbol),
                    _ => None,
                }
            {
                let supplied = crate::source_state::references::StaticArgumentCall::Expression(
                    expression, call,
                )
                .arguments(program);
                let position = if callee.conformance_bounds.is_empty() {
                    let parameters = program.machine_type_parameters(callee);
                    (parameters.len() == supplied.len())
                        .then(|| {
                            parameters
                                .iter()
                                .position(|parameter| parameter.symbol == *binder)
                        })
                        .flatten()
                } else {
                    let parameters = program.machine_callable_parameters(callee);
                    (parameters.len() == supplied.len())
                        .then(|| {
                            parameters
                                .iter()
                                .position(|parameter| parameter.symbol == *binder)
                        })
                        .flatten()
                };
                if let Some(position) = position {
                    let argument = &supplied[position];
                    if argument.type_reference.is_valid()
                        && program
                            .type_reference_table
                            .contains_type_reference(argument.type_reference)
                    {
                        return Some(argument.type_reference);
                    }
                }
            }
            return None;
        }
        match table.expression(expression) {
            ExpressionNode::Block(block) => self.get(program, owner, block.tail),
            ExpressionNode::SavedSubject(saved) => {
                self.get(program, owner, program.saved_value_source(saved)?)
            }
            ExpressionNode::Member(member) => {
                let receiver = self.get(program, owner, member.receiver)?;
                selected_member_value_type(program, receiver, member.selection)
            }
            // An atomic load observes the cell's resident type, which
            // `Atomic<T>` writes as its one argument (concurrency.md,
            // "Atomic operations"). A shorthand's resident is a bare carrier
            // with no written reference.
            ExpressionNode::Atomic(atomic)
                if matches!(
                    atomic.ordering,
                    language_core::atomic::AtomicOrderingPlan::Load(_)
                ) =>
            {
                let mut cell = self.get(program, owner, atomic.value)?;
                loop {
                    match program.type_reference_table.type_reference(cell) {
                        TypeReferenceNode::Reference { referee, .. } => cell = *referee,
                        TypeReferenceNode::Generic {
                            base_symbol,
                            arguments,
                            lifetime_arguments,
                            ..
                        } if lifetime_arguments.is_empty()
                            && program.symbols.builtin_type_atom(*base_symbol)
                                == Some(BuiltinTypeAtom::Atomic) =>
                        {
                            let [resident] = program
                                .type_reference_table
                                .type_reference_handles(*arguments)
                            else {
                                return None;
                            };
                            return Some(*resident);
                        }
                        _ => return None,
                    }
                }
            }
            // A `match` has the common type of its typed arms; anonymous numeric arms
            // adopt that numeric type, and disagreeing arms yield `None`.
            ExpressionNode::Match(dispatch) => {
                let mut joined = TypeReferenceHandle::invalid();
                let mut joined_identity = None;
                let mut has_anonymous = false;
                for arm in table.match_arms(dispatch.arms) {
                    if crate::source_state::closed_numeric::has_anonymous_numeric_results(
                        program, arm.value,
                    ) {
                        has_anonymous = true;
                        continue;
                    }
                    let candidate = self.get(program, owner, arm.value)?;
                    if joined.is_valid() && joined == candidate {
                        continue;
                    }
                    if !program.contains_type_reference(candidate) {
                        return None;
                    }
                    if !joined.is_valid() {
                        joined = candidate;
                    } else {
                        let expected = *joined_identity
                            .get_or_insert_with(|| program.normalized_type_identity(joined));
                        if expected != program.normalized_type_identity(candidate) {
                            return None;
                        }
                    }
                }
                if !joined.is_valid() {
                    return None;
                }
                if has_anonymous {
                    let base = crate::source_state::operator::unconstrained_type_reference(
                        program, joined,
                    )?;
                    let TypeReferenceNode::Named { symbol, .. } =
                        program.type_reference_table.type_reference(base)
                    else {
                        return None;
                    };
                    if !matches!(
                        program.symbols.builtin_type_atom(*symbol),
                        Some(
                            BuiltinTypeAtom::Integer(_)
                                | BuiltinTypeAtom::F32
                                | BuiltinTypeAtom::F64
                        )
                    ) {
                        return None;
                    }
                }
                Some(joined)
            }
            ExpressionNode::Indexed(_)
                if let Some(result) = self.selected_operator_result(program, owner, expression) =>
            {
                Some(result)
            }
            ExpressionNode::Integer(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Name(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Call(_) => {
                declared_callable_value_type(program, owner, expression).ok()
            }
            // Resolved casts carry `result_type`; plain exact value casts yield `target_type`.
            ExpressionNode::Cast(cast) if cast.result_type.is_valid() => Some(cast.result_type),
            ExpressionNode::Cast(cast)
                if cast.form == language_core::CastForm::Value
                    && cast.domain == ArithmeticDomain::Exact
                    && cast.semantic_domain.is_empty()
                    && cast.target_type.is_valid() =>
            {
                Some(cast.target_type)
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
                let operand = self.get(program, owner, unary.operand)?;
                let bare = program
                    .type_reference_table
                    .unconstrained_type_reference(operand);
                match program.type_reference_table.type_reference(bare) {
                    TypeReferenceNode::Reference { referee, .. } => Some(*referee),
                    _ => None,
                }
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::BitwiseNot => {
                if let Some(result) = self.selected_operator_result(program, owner, expression) {
                    return Some(result);
                }
                let operand = self.get(program, owner, unary.operand)?;
                if crate::source_state::operator::core_integer_operand(program, operand).is_some() {
                    return Some(operand);
                }
                // Builtin `~` preserves a bare type parameter; the checker verifies eligibility.
                matches!(
                    program.type_reference_table.type_reference(operand),
                    TypeReferenceNode::Named { symbol, .. }
                        if program.symbols.get(*symbol).kind == SymbolKind::TypeParameter
                )
                .then_some(operand)
            }
            ExpressionNode::Binary(binary)
                if crate::source_state::operator::comparison_operator_spelling(binary.operator)
                    .is_some() =>
            {
                if let Some(result) = self.selected_operator_result(program, owner, expression) {
                    return Some(result);
                }
                program
                    .symbols
                    .builtin_atom_symbol(BuiltinTypeAtom::Bool)
                    .and_then(|symbol| {
                        program
                            .type_reference_table
                            .find_named_type_reference(symbol)
                    })
            }
            // Use the selected operator's declared return type before any outer cast.
            ExpressionNode::Binary(binary) if binary.operator.is_arithmetic() => {
                let mut operands = [None; 2];
                for (slot, operand) in operands.iter_mut().zip([binary.left, binary.right]) {
                    *slot = if crate::source_state::closed_numeric::has_anonymous_numeric_results(
                        program, operand,
                    ) {
                        None
                    } else {
                        Some(self.get(program, owner, operand)?)
                    };
                }
                if let Some(result) =
                    Self::selected_binary_operator_result(program, owner, expression, &operands)
                {
                    return Some(result);
                }
                let [left, right] = operands;
                if let Some(result) = crate::source_state::operator::core_integer_result(
                    program,
                    binary.operator,
                    binary.policy,
                    left,
                    right,
                ) {
                    return Some(result);
                }
                // Builtin shifts return the left operand's type even when value and count differ.
                if binary.operator.is_shift() {
                    let is_bare_scalar_or_parameter = |reference: TypeReferenceHandle| {
                        matches!(
                            program.type_reference_table.type_reference(reference),
                            TypeReferenceNode::Named { symbol, .. }
                                if matches!(
                                    program.symbols.get(*symbol).kind,
                                    SymbolKind::BuiltinType | SymbolKind::TypeParameter
                                )
                        )
                    };
                    if let Some(left) = left
                        && is_bare_scalar_or_parameter(left)
                        && right.is_none_or(is_bare_scalar_or_parameter)
                    {
                        return Some(left);
                    }
                    return None;
                }
                // Policy and bitwise ops preserve a bare type parameter; the checker verifies eligibility.
                let allows_type_parameter = binary.policy != ArithmeticDomain::Exact
                    || matches!(
                        binary.operator,
                        BinaryOperator::BitwiseAnd
                            | BinaryOperator::BitwiseOr
                            | BinaryOperator::BitwiseXor
                    );
                let mut result = None;
                for reference in operands.into_iter().flatten() {
                    let TypeReferenceNode::Named { symbol, .. } =
                        program.type_reference_table.type_reference(reference)
                    else {
                        return None;
                    };
                    let kind = program.symbols.get(*symbol).kind;
                    if !(kind == SymbolKind::BuiltinType
                        || (allows_type_parameter && kind == SymbolKind::TypeParameter))
                        || result.is_some_and(|earlier| earlier != *symbol)
                    {
                        return None;
                    }
                    result = Some(*symbol);
                }
                result.and_then(|_| left.or(right))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expression_type_storage_handles_inline_overwrites_spill_and_rehash() {
        let mut storage = ExpressionTypeStorage::default();
        let owner = SymbolHandle::from_arena_index(1);
        let other_owner = SymbolHandle::from_arena_index(2);

        let first = (owner, ExpressionHandle::from_arena_index(1));
        assert_eq!(storage.get(first), None);
        storage.insert(first, None);
        assert_eq!(storage.get(first), Some(None));
        let first_ty = Some(TypeReferenceHandle::from_arena_index(10));
        storage.insert(first, first_ty);
        assert_eq!(storage.get(first), Some(first_ty));

        for index in 2u32..=64 {
            let key = (owner, ExpressionHandle::from_arena_index(index));
            let value = if index % 3 == 0 {
                None
            } else {
                Some(TypeReferenceHandle::from_arena_index(index + 100))
            };
            storage.insert(key, value);
        }
        let cross_owner = (other_owner, ExpressionHandle::from_arena_index(1));
        let cross_ty = Some(TypeReferenceHandle::from_arena_index(999));
        storage.insert(cross_owner, cross_ty);

        assert_eq!(storage.get(first), Some(first_ty));
        assert_eq!(storage.get(cross_owner), Some(cross_ty));
        for index in 2u32..=64 {
            let key = (owner, ExpressionHandle::from_arena_index(index));
            let expected = if index % 3 == 0 {
                None
            } else {
                Some(TypeReferenceHandle::from_arena_index(index + 100))
            };
            assert_eq!(storage.get(key), Some(expected));
        }

        let updated = Some(TypeReferenceHandle::from_arena_index(777));
        storage.insert((owner, ExpressionHandle::from_arena_index(42)), updated);
        assert_eq!(
            storage.get((owner, ExpressionHandle::from_arena_index(42))),
            Some(updated)
        );
    }
}
