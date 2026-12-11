use crate::source_state::TypedTrees;
use crate::source_state::declarations::operator::operand_signatures::normalized_operand_parameters;
use crate::source_state::declarations::operator::type_matching::type_reference_matches;
use crate::source_state::declarations::operator::{
    OperatorConstBinding, OperatorDefinition, SpelledOperator,
    selected_trait_operator_meaning_exists, trait_scope_operator_meaning_exists,
};
use crate::source_state::expression::BinaryOperator;
use crate::source_state::operator::indexing;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use language_core::operator_spelling::OperatorSpelling;
use numerics::arithmetic::ArithmeticDomain;
use symbols::SymbolHandle;

pub fn resolve_spelling<'program>(
    program: &'program TypedTrees,
    spelling: OperatorSpelling,
    receiver_type: Option<TypeReferenceHandle>,
    use_site: source_text::SourceSpan,
) -> Vec<SpelledOperator<'program>> {
    spelled_candidates(program, spelling, receiver_type, use_site).collect()
}

/// Coarse parameter classification derived once when caching visible operator rows.
/// Every rejection is a sound necessary condition of `operand_bindings_for_signature`.
#[derive(Clone, Copy)]
enum ParameterFilter {
    Any,
    /// Parameter carries non-empty constraints, so `has_no_qualifications` is always false
    /// regardless of substitutions; unqualified actuals and anonymous literals cannot match.
    RequiresQualification,
    /// Unqualified concrete `Named { symbol }` (not a type parameter of the operator):
    /// rejects qualified actuals and any unqualified builtin `Named` with a different symbol.
    UnqualifiedNamed(SymbolHandle),
    /// Unqualified concrete non-`Named` node (`Reference`, `FixedArray`, `Slice`, `Unit`,
    /// `Callable`, or non-layout `Generic`): rejects any unqualified builtin `Named` actual.
    UnqualifiedNonNamed,
}

#[derive(Clone, Copy)]
enum ActualFilter {
    Unknown,
    UnqualifiedBuiltin(SymbolHandle),
    UnqualifiedOther,
    Qualified,
}

impl ActualFilter {
    fn of(program: &TypedTrees, operand: Option<TypeReferenceHandle>) -> Self {
        let Some(reference) = operand else {
            return Self::Unknown;
        };
        if !program.contains_type_reference(reference) {
            return Self::Qualified;
        }
        if let TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(reference)
            && symbol.is_valid()
            && program.symbols.builtin_type_atom(*symbol).is_some()
        {
            return Self::UnqualifiedBuiltin(*symbol);
        }
        if has_no_qualifications(program, reference, &[]) {
            Self::UnqualifiedOther
        } else {
            Self::Qualified
        }
    }
}

impl ParameterFilter {
    fn from_expected(
        program: &TypedTrees,
        expected: TypeReferenceHandle,
        type_parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    ) -> Self {
        if !program.contains_type_reference(expected) {
            return Self::Any;
        }
        if expected_requires_qualification(program, expected) {
            return Self::RequiresQualification;
        }
        match program.type_reference_table.type_reference(expected) {
            TypeReferenceNode::Named { symbol, name } => {
                if !symbol.is_valid()
                    || type_parameters
                        .iter()
                        .any(|parameter| parameter.symbol == *symbol || parameter.name == *name)
                {
                    Self::Any
                } else {
                    Self::UnqualifiedNamed(*symbol)
                }
            }
            TypeReferenceNode::Generic {
                base_symbol,
                base_name,
                ..
            } => {
                if program.layout_storage_arguments(expected).is_some()
                    || !base_symbol.is_valid()
                    || type_parameters.iter().any(|parameter| {
                        parameter.symbol == *base_symbol || parameter.name == *base_name
                    })
                {
                    Self::Any
                } else {
                    Self::UnqualifiedNonNamed
                }
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Unit
            | TypeReferenceNode::Callable { .. } => Self::UnqualifiedNonNamed,
            TypeReferenceNode::Constrained { .. } | TypeReferenceNode::ConstExpression(_) => {
                Self::Any
            }
        }
    }

    fn may_match(self, actual: ActualFilter) -> bool {
        match (self, actual) {
            (Self::Any, _) => true,
            (Self::RequiresQualification, ActualFilter::Qualified) => true,
            (Self::RequiresQualification, _) => false,
            (Self::UnqualifiedNamed(_), ActualFilter::Qualified) => false,
            (Self::UnqualifiedNamed(expected), ActualFilter::UnqualifiedBuiltin(actual)) => {
                expected == actual
            }
            (Self::UnqualifiedNamed(_), _) => true,
            (Self::UnqualifiedNonNamed, ActualFilter::UnqualifiedBuiltin(_)) => false,
            (Self::UnqualifiedNonNamed, _) => true,
        }
    }
}

fn expected_requires_qualification(
    program: &TypedTrees,
    mut reference: TypeReferenceHandle,
) -> bool {
    loop {
        if !program.contains_type_reference(reference) {
            return false;
        }
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Reference { referee, .. } => reference = *referee,
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                if program
                    .type_reference_table
                    .constraint_span(*constraints)
                    .is_some_and(|nodes| !nodes.is_empty())
                {
                    return true;
                }
                reference = *base_type;
            }
            _ => match program.layout_storage_arguments(reference) {
                Some(storage) => reference = storage.semantic_type,
                None => return false,
            },
        }
    }
}

#[derive(Clone, Copy)]
struct CachedVisibleRow {
    row: crate::source_state::declaration_index::OperatorSpellingRow,
    arity: u8,
    is_sealed_collection: bool,
    filters: [ParameterFilter; 3],
}

/// Per-file cache of visible operator rows keyed by `(SourceId, OperatorSpelling)`
/// so repeated operator sites avoid rescanning imports, visibility, and incompatible signatures.
#[derive(Default)]
pub struct VisibleOperatorIndex {
    slots: Vec<
        Option<(
            (source_text::SourceId, OperatorSpelling),
            Vec<CachedVisibleRow>,
        )>,
    >,
    len: usize,
    boundary_operator_mask: Option<u32>,
}

impl VisibleOperatorIndex {
    fn hash_key(key: (source_text::SourceId, OperatorSpelling)) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(16);
        let mut next: Vec<
            Option<(
                (source_text::SourceId, OperatorSpelling),
                Vec<CachedVisibleRow>,
            )>,
        > = Vec::with_capacity(new_cap);
        next.resize_with(new_cap, || None);
        let mask = new_cap - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot_index = Self::hash_key(entry.0) & mask;
            while next[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next[slot_index] = Some(entry);
        }
        self.slots = next;
    }

    /// Returns whether any non-generic boundary trait in `program` declares a non-generic
    /// requirement with `spelling`. Cached once across the cohort so ordinary builtin
    /// operators skip scanning `program.traits()` when no boundary trait declares that spelling.
    pub fn has_boundary_trait_operator(
        &mut self,
        program: &TypedTrees,
        spelling: OperatorSpelling,
    ) -> bool {
        let mask = *self.boundary_operator_mask.get_or_insert_with(|| {
            let mut bits = 0u32;
            for declaration in program.traits() {
                if !declaration.is_boundary
                    || !program.trait_type_parameters(declaration).is_empty()
                {
                    continue;
                }
                for requirement in program.trait_machine_signatures(declaration) {
                    if let Some(op) = requirement.spelling
                        && program
                            .state_signature_type_parameters(requirement)
                            .is_empty()
                    {
                        bits |= 1u32 << (op as u32);
                    }
                }
            }
            bits
        });
        (mask & (1u32 << (spelling as u32))) != 0
    }

    fn visible_rows(
        &mut self,
        program: &TypedTrees,
        spelling: OperatorSpelling,
        use_site: source_text::SourceSpan,
    ) -> &[CachedVisibleRow] {
        let key = (use_site.source_id, spelling);
        let hash = Self::hash_key(key);
        if !self.slots.is_empty() {
            let mask = self.slots.len() - 1;
            let mut slot_index = hash & mask;
            while let Some((existing, _)) = &self.slots[slot_index] {
                if *existing == key {
                    return &self.slots[slot_index].as_ref().expect("occupied row").1;
                }
                slot_index = (slot_index + 1) & mask;
            }
        }
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = hash & mask;
        while self.slots[slot_index].is_some() {
            slot_index = (slot_index + 1) & mask;
        }
        let rows = program
            .operator_spelling_rows(spelling)
            .into_iter()
            .filter_map(|row| {
                let candidate = row_to_spelled(program, row);
                if !spelled_candidate_visible(program, &candidate, use_site) {
                    return None;
                }
                let parameters = program.operator_parameters(candidate.operator);
                let type_parameters = program.operator_type_parameters(candidate.operator);
                let arity = u8::try_from(parameters.len()).unwrap_or(u8::MAX);
                let mut filters = [ParameterFilter::Any; 3];
                if parameters.len() <= 3 {
                    for (slot, parameter) in filters.iter_mut().zip(parameters.iter()) {
                        *slot = ParameterFilter::from_expected(
                            program,
                            parameter.type_reference,
                            type_parameters,
                        );
                    }
                }
                Some(CachedVisibleRow {
                    row,
                    arity,
                    is_sealed_collection: is_sealed_collection_operator(
                        program,
                        candidate.operator,
                    ),
                    filters,
                })
            })
            .collect();
        self.slots[slot_index] = Some((key, rows));
        self.len += 1;
        &self.slots[slot_index].as_ref().expect("inserted row").1
    }

    pub fn resolve_spelling_for_operands<'program>(
        &mut self,
        program: &'program TypedTrees,
        spelling: OperatorSpelling,
        operand_types: &[Option<TypeReferenceHandle>],
        use_site: source_text::SourceSpan,
    ) -> Vec<SpelledOperator<'program>> {
        let arity = operand_types.len();
        let mut actual_filters = [ActualFilter::Unknown; 3];
        if arity <= 3 {
            for (slot, &reference) in actual_filters.iter_mut().zip(operand_types) {
                *slot = ActualFilter::of(program, reference);
            }
        }
        let mut stack = [OperandType::Unknown; 3];
        let heap;
        let operands: &[OperandType] = if arity <= 3 {
            for (slot, &reference) in stack.iter_mut().zip(operand_types) {
                *slot = OperandType::from_reference(reference);
            }
            &stack[..arity]
        } else {
            heap = operand_types
                .iter()
                .copied()
                .map(OperandType::from_reference)
                .collect::<Vec<_>>();
            &heap
        };
        let mut matches = Vec::new();
        for cached in self.visible_rows(program, spelling, use_site) {
            if arity <= 3 {
                if cached.arity as usize != arity {
                    continue;
                }
                let mut compatible = true;
                for position in 0..arity {
                    if !cached.filters[position].may_match(actual_filters[position]) {
                        compatible = false;
                        break;
                    }
                }
                if !compatible {
                    continue;
                }
            }
            let candidate = row_to_spelled(program, cached.row);
            if operator_matches_operands(program, candidate.operator, operands) {
                matches.push(candidate);
            }
        }
        matches
    }

    pub fn resolve_indexed_spelling_for_operands<'program>(
        &mut self,
        program: &'program TypedTrees,
        spelling: OperatorSpelling,
        operand_types: &[Option<TypeReferenceHandle>],
        use_site: source_text::SourceSpan,
    ) -> Vec<SpelledOperator<'program>> {
        if !matches!(spelling, OperatorSpelling::Index | OperatorSpelling::Range) {
            return Vec::new();
        }
        let arity = operand_types.len();
        let mut actual_filters = [ActualFilter::Unknown; 3];
        if arity <= 3 {
            for (slot, &reference) in actual_filters.iter_mut().zip(operand_types) {
                *slot = ActualFilter::of(program, reference);
            }
        }
        let mut stack = [OperandType::Unknown; 3];
        let heap;
        let operands: &[OperandType] = if arity <= 3 {
            for (slot, &reference) in stack.iter_mut().zip(operand_types) {
                *slot = OperandType::from_reference(reference);
            }
            &stack[..arity]
        } else {
            heap = operand_types
                .iter()
                .copied()
                .map(OperandType::from_reference)
                .collect::<Vec<_>>();
            &heap
        };
        let mut matches = Vec::new();
        for cached in self.visible_rows(program, spelling, use_site) {
            if cached.is_sealed_collection {
                continue;
            }
            if arity <= 3 {
                if cached.arity as usize != arity {
                    continue;
                }
                // Slot 0 is the indexed collection and may unwrap references or collection views;
                // slots 1..arity are ordinary index/endpoint operands.
                let mut compatible = true;
                for position in 1..arity {
                    if !cached.filters[position].may_match(actual_filters[position]) {
                        compatible = false;
                        break;
                    }
                }
                if !compatible {
                    continue;
                }
            }
            let candidate = row_to_spelled(program, cached.row);
            if operator_matches_operands_with_indexed_collection(
                program,
                candidate.operator,
                operands,
                true,
            ) {
                matches.push(candidate);
            }
        }
        matches
    }
}

fn row_to_spelled<'program>(
    program: &'program TypedTrees,
    row: crate::source_state::declaration_index::OperatorSpellingRow,
) -> SpelledOperator<'program> {
    use crate::source_state::declaration_index::OperatorSpellingRow;
    match row {
        OperatorSpellingRow::Root(handle) => {
            let operator = program.operators.get(handle);
            SpelledOperator {
                operator,
                domain: operator
                    .home_domain
                    .is_valid()
                    .then(|| {
                        crate::source_state::domain::domain_by_symbol(program, operator.home_domain)
                    })
                    .flatten(),
            }
        }
        OperatorSpellingRow::Domain { operator, domain } => SpelledOperator {
            operator: program.operators.get(operator),
            domain: Some(program.domain_definitions.get(domain)),
        },
    }
}

fn spelled_candidate_visible(
    program: &TypedTrees,
    candidate: &SpelledOperator<'_>,
    use_site: source_text::SourceSpan,
) -> bool {
    let declaration = program
        .symbols
        .symbol_provenance_source_span(candidate.operator.symbol);
    let visible = candidate.operator.is_public
        || declaration
            .is_none_or(|declaration| program.symbols.same_source_package(use_site, declaration));
    if !visible
        || !program
            .symbols
            .source_reference_can_see_symbol(use_site, candidate.operator.symbol)
    {
        return false;
    }
    candidate.domain.is_some()
        || super::primitive_float::is_default_primitive_operator(program, candidate.operator)
        || program
            .symbols
            .source_reference_may_select_symbol(use_site, candidate.operator.symbol)
}

pub(super) fn spelled_candidates<'program>(
    program: &'program TypedTrees,
    spelling: OperatorSpelling,
    receiver_type: Option<TypeReferenceHandle>,
    use_site: source_text::SourceSpan,
) -> impl Iterator<Item = SpelledOperator<'program>> + 'program {
    program
        .operator_spelling_rows(spelling)
        .into_iter()
        .map(move |row| row_to_spelled(program, row))
        .filter(move |candidate| spelled_candidate_visible(program, candidate, use_site))
        .filter(move |candidate| match receiver_type {
            Some(receiver_type) => {
                operator_matches_receiver(program, candidate.operator, receiver_type)
            }
            None => true,
        })
}

pub fn binary_operator_spelling(operator: BinaryOperator) -> Option<OperatorSpelling> {
    Some(match operator {
        BinaryOperator::Add => OperatorSpelling::Add,
        BinaryOperator::Subtract => OperatorSpelling::Subtract,
        BinaryOperator::Multiply => OperatorSpelling::Multiply,
        BinaryOperator::Divide => OperatorSpelling::Divide,
        BinaryOperator::Modulo => OperatorSpelling::Modulo,
        BinaryOperator::BitwiseAnd => OperatorSpelling::BitAnd,
        BinaryOperator::BitwiseOr => OperatorSpelling::BitOr,
        BinaryOperator::BitwiseXor => OperatorSpelling::BitXor,
        BinaryOperator::ShiftLeft => OperatorSpelling::ShiftLeft,
        BinaryOperator::ShiftRight => OperatorSpelling::ShiftRight,
        _ => return comparison_operator_spelling(operator),
    })
}

pub const fn comparison_operator_spelling(operator: BinaryOperator) -> Option<OperatorSpelling> {
    Some(match operator {
        BinaryOperator::Equal => OperatorSpelling::Equal,
        BinaryOperator::NotEqual => OperatorSpelling::NotEqual,
        BinaryOperator::Less => OperatorSpelling::Less,
        BinaryOperator::LessOrEqual => OperatorSpelling::LessEqual,
        BinaryOperator::Greater => OperatorSpelling::Greater,
        BinaryOperator::GreaterOrEqual => OperatorSpelling::GreaterEqual,
        _ => return None,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CoreIntegerCarrier {
    Concrete(symbols::BuiltinTypeAtom),
    Family(SymbolHandle, TypeReferenceHandle),
}

fn core_integer_carrier_operand(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Option<(TypeReferenceHandle, CoreIntegerCarrier, ArithmeticDomain)> {
    use crate::source_state::types::TypeConstraintNode;
    let table = &program.type_reference_table;
    if !table.contains_type_reference(reference) {
        return None;
    }
    if let TypeReferenceNode::Reference { referee, .. } = table.type_reference(reference) {
        let value = scalar_operand_read_type(program, reference, *referee);
        return (value != reference)
            .then(|| core_integer_carrier_operand(program, value))
            .flatten();
    }
    let (bare, policy) = match table.type_reference(reference) {
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let mut policy = ArithmeticDomain::Exact;
            for constraint in table.constraint_span(*constraints)? {
                let TypeConstraintNode::ArithmeticDomain(current) = constraint else {
                    return None;
                };
                if *current != ArithmeticDomain::Exact {
                    if policy != ArithmeticDomain::Exact {
                        return None;
                    }
                    policy = *current;
                }
            }
            (*base_type, policy)
        }
        _ => (reference, ArithmeticDomain::Exact),
    };
    let carrier = match table.type_reference(bare) {
        TypeReferenceNode::Named { symbol, .. } => {
            let atom @ symbols::BuiltinTypeAtom::Integer(_) =
                program.symbols.builtin_type_atom(*symbol)?
            else {
                return None;
            };
            CoreIntegerCarrier::Concrete(atom)
        }
        TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            ..
        } if program.symbols.integer_family(*base_symbol).is_some() => {
            let [width] = table.type_reference_handles(*arguments) else {
                return None;
            };
            CoreIntegerCarrier::Family(*base_symbol, *width)
        }
        _ => return None,
    };
    Some((bare, carrier, policy))
}

/// Infers the result type of a core integer operator before any enclosing cast,
/// rejecting domain-qualified operands and landing anonymous literals to the
/// partner's type.
pub fn core_integer_result(
    program: &TypedTrees,
    operator: BinaryOperator,
    written: ArithmeticDomain,
    left: Option<TypeReferenceHandle>,
    right: Option<TypeReferenceHandle>,
) -> Option<TypeReferenceHandle> {
    let read = |reference| match reference {
        Some(reference) => core_integer_carrier_operand(program, reference).map(Some),
        None => Some(None),
    };
    let left_type = read(left)?;
    let policy = |operand: Option<(TypeReferenceHandle, CoreIntegerCarrier, ArithmeticDomain)>| {
        operand.map_or(ArithmeticDomain::Exact, |(_, _, policy)| policy)
    };
    if operator.is_shift()
        && let Some((_, _, left_policy)) = left_type
        && (written == ArithmeticDomain::Exact || left_policy == ArithmeticDomain::Exact)
        && right.is_some_and(|r| {
            read(Some(r)).is_none() && operator_operand_is_qualified(program, r) == Some(false)
        })
    {
        return left;
    }
    let right_type = read(right)?;
    if written != ArithmeticDomain::Exact
        && [policy(left_type), policy(right_type)]
            .into_iter()
            .any(|policy| policy != ArithmeticDomain::Exact)
    {
        return None;
    }
    if operator.is_shift() {
        // A shift count can supply the bare type for an anonymous value,
        // without copying the count's qualification onto the result.
        return left.or_else(|| right_type.map(|(bare, _, _)| bare));
    }
    if let (Some((_, left_carrier, _)), Some((_, right_carrier, _))) = (left_type, right_type)
        && left_carrier != right_carrier
    {
        return None;
    }
    let result_policy = operator.core_integer_policy(policy(left_type), policy(right_type))?;
    if result_policy == ArithmeticDomain::Exact {
        return left_type.or(right_type).map(|(bare, _, _)| bare);
    }
    if policy(left_type) == result_policy {
        left
    } else {
        right
    }
}

pub fn core_integer_operand(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Option<(
    TypeReferenceHandle,
    symbols::BuiltinTypeAtom,
    ArithmeticDomain,
)> {
    let (bare, CoreIntegerCarrier::Concrete(atom), policy) =
        core_integer_carrier_operand(program, reference)?
    else {
        return None;
    };
    Some((bare, atom, policy))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperandType {
    Reference(TypeReferenceHandle),
    Primitive(crate::source_state::types::PrimitiveType),
    Unknown,
}

impl OperandType {
    pub fn from_reference(type_reference: Option<TypeReferenceHandle>) -> Self {
        type_reference.map_or(Self::Unknown, Self::Reference)
    }
}

pub fn resolve_spelling_for_operands<'program>(
    program: &'program TypedTrees,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
    use_site: source_text::SourceSpan,
) -> Vec<SpelledOperator<'program>> {
    if operand_types.len() <= 3 {
        let mut stack = [OperandType::Unknown; 3];
        for (slot, &reference) in stack.iter_mut().zip(operand_types) {
            *slot = OperandType::from_reference(reference);
        }
        return resolve_spelling_for_operand_types(
            program,
            spelling,
            &stack[..operand_types.len()],
            use_site,
        );
    }
    let heap = operand_types
        .iter()
        .copied()
        .map(OperandType::from_reference)
        .collect::<Vec<_>>();
    resolve_spelling_for_operand_types(program, spelling, &heap, use_site)
}

pub fn resolve_spelling_for_operand_types<'program>(
    program: &'program TypedTrees,
    spelling: OperatorSpelling,
    operand_types: &[OperandType],
    use_site: source_text::SourceSpan,
) -> Vec<SpelledOperator<'program>> {
    spelled_candidates(program, spelling, None, use_site)
        .filter(|candidate| operator_matches_operands(program, candidate.operator, operand_types))
        .collect()
}

/// True if a trait or bound operator in scope overrides the builtin meaning.
pub fn has_scoped_operator_meaning(
    program: &TypedTrees,
    owner_symbol: SymbolHandle,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
) -> bool {
    let machine_symbol = program
        .machine_holding_state(owner_symbol)
        .map_or(owner_symbol, |machine| machine.symbol);
    let abstract_trait_meaning = owner_symbol.is_valid() && {
        let parent = program.symbols.get(owner_symbol).parent;
        parent.is_valid()
            && program.symbols.symbols().nodes().is_valid(parent)
            && program.symbols.get(parent).kind == symbols::SymbolKind::Trait
            && program
                .trait_definition_by_symbol(parent)
                .is_some_and(|definition| {
                    program
                        .trait_machine_signature_by_symbol(definition, owner_symbol)
                        .is_some()
                        && trait_scope_operator_meaning_exists(
                            program,
                            definition,
                            spelling,
                            operand_types,
                        )
                })
    };
    abstract_trait_meaning
        || selected_trait_operator_meaning_exists(program, machine_symbol, spelling, operand_types)
        || !super::bound_trait_operator_meanings(program, machine_symbol, spelling, operand_types)
            .is_empty()
        || super::trait_operators::abstract_requirement_may_have_operator_bound(
            program,
            owner_symbol,
            spelling,
        )
}

pub fn has_builtin_spelled_expression_meaning(
    program: &TypedTrees,
    owner_symbol: SymbolHandle,
    expression: crate::source_state::expression::ExpressionHandle,
    spelling: OperatorSpelling,
    operand_types: &[Option<TypeReferenceHandle>],
) -> bool {
    if !operand_types.iter().flatten().all(|reference| {
        // Builtins require unqualified operands, checking through
        // references and layout wrappers just like declaration matching.
        operator_operand_is_qualified(program, *reference) == Some(false)
    }) || !crate::source_state::closed_numeric::has_builtin_anonymous_operands(
        program, expression, spelling,
    ) || has_scoped_operator_meaning(program, owner_symbol, spelling, operand_types)
    {
        return false;
    }
    let anonymous_operands = operand_types.iter().all(Option::is_none)
        && program
            .expression_table
            .binary_node(expression)
            .is_some_and(|binary| {
                crate::source_state::closed_numeric::has_anonymous_numeric_results(
                    program,
                    binary.left,
                ) && crate::source_state::closed_numeric::has_anonymous_numeric_results(
                    program,
                    binary.right,
                )
            });
    if anonymous_operands {
        return true;
    }
    let use_site = program.expression_table.source_span(expression);
    if operand_types.len() <= 3 {
        let mut stack = [OperandType::Unknown; 3];
        for (slot, &reference) in stack.iter_mut().zip(operand_types) {
            *slot = OperandType::from_reference(reference);
        }
        return !spelling_for_operands_exists(
            program,
            spelling,
            &stack[..operand_types.len()],
            use_site,
        );
    }
    let heap = operand_types
        .iter()
        .copied()
        .map(OperandType::from_reference)
        .collect::<Vec<_>>();
    !spelling_for_operands_exists(program, spelling, &heap, use_site)
}

pub(crate) fn is_sealed_collection_operator(
    program: &TypedTrees,
    operator: &OperatorDefinition,
) -> bool {
    matches!(
        program.sealed_callable(operator.symbol),
        Some(
            language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                language_core::sealed_intrinsics::CompilerPrimitive::Collection(_)
            )
        )
    )
}

fn spelling_for_operands_exists(
    program: &TypedTrees,
    spelling: OperatorSpelling,
    operand_types: &[OperandType],
    use_site: source_text::SourceSpan,
) -> bool {
    spelled_candidates(program, spelling, None, use_site)
        .filter(|candidate| !is_sealed_collection_operator(program, candidate.operator))
        .any(|candidate| operator_matches_operands(program, candidate.operator, operand_types))
}

fn operator_matches_operands(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    operand_types: &[OperandType],
) -> bool {
    operator_matches_operands_with_indexed_collection(program, operator, operand_types, false)
}

#[derive(Debug, Clone, Default)]
pub struct OperatorOperandBindings {
    pub types: Vec<(SymbolHandle, TypeReferenceHandle)>,
    pub constants: Vec<OperatorConstBinding>,
}

pub(crate) fn operator_matches_operands_with_indexed_collection(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    operand_types: &[OperandType],
    indexed_collection: bool,
) -> bool {
    operand_bindings_with_indexed_collection(program, operator, operand_types, indexed_collection)
        .is_some()
}

pub(super) fn operand_bindings_with_indexed_collection(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    operand_types: &[OperandType],
    indexed_collection: bool,
) -> Option<OperatorOperandBindings> {
    let shift_partner_landing = matches!(
        operator.spelling,
        Some(OperatorSpelling::ShiftLeft | OperatorSpelling::ShiftRight)
    );
    operand_bindings_for_signature(
        program,
        program.operator_parameters(operator),
        program.operator_type_parameters(operator),
        operand_types,
        indexed_collection,
        shift_partner_landing,
        None,
    )
}

/// Matches operand types against a direct operator or trait member signature
/// (starting from the trait's type bindings when present).
pub(super) fn operand_bindings_for_signature(
    program: &TypedTrees,
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
    type_parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    operand_types: &[OperandType],
    indexed_collection: bool,
    shift_partner_landing: bool,
    trait_scope: Option<&crate::source_state::trait_definition::AppliedTraitScope<'_>>,
) -> Option<OperatorOperandBindings> {
    if parameters.len() != operand_types.len() {
        return None;
    }
    use super::type_matching::OperatorTypeScope;
    let type_scope = trait_scope.map_or(OperatorTypeScope::Declaration, OperatorTypeScope::Trait);
    let mut bindings = Vec::new();
    if let Some(scope) = trait_scope {
        for parameter in program.trait_type_parameters(scope.declaration) {
            let argument = scope.parameter_argument(program, parameter.symbol);
            if program.contains_type_reference(argument) {
                bindings.push((parameter.symbol, argument));
            }
        }
    }
    let supplied = bindings.len();
    let mut const_bindings = Vec::new();
    let matches = operand_types
        .iter()
        .zip(normalized_operand_parameters(parameters))
        .enumerate()
        .all(|(position, (actual, expected))| {
            let actual = match *actual {
                OperandType::Unknown | OperandType::Primitive(_) => return true,
                OperandType::Reference(actual) => actual,
            };
            let collection = indexed_collection && position == 0;
            let expected = expected.type_reference;
            let (left, right) = if collection {
                indexing::shared_collection_elements(program, actual, expected)
                    .unwrap_or((actual, expected))
            } else {
                (
                    scalar_operand_read_type(program, actual, expected),
                    expected,
                )
            };
            let mut matches = |left, right| {
                super::type_matching::type_reference_matches_with_policy(
                    program,
                    left,
                    right,
                    None,
                    type_parameters,
                    &mut bindings,
                    &mut const_bindings,
                    type_scope,
                )
            };
            let direct_match = matches(left, right);
            let matched = direct_match
                || (collection
                    && indexing::borrowed_collection_types(program, actual, expected)
                        .is_some_and(|(actual, expected)| matches(actual, expected)));
            matched
                && (direct_match && !collection && left == actual && right == expected
                    || (qualifications_match(
                        program,
                        actual,
                        expected,
                        &bindings,
                        &const_bindings,
                    ) && super::type_matching::domain_arguments_match(
                        program,
                        actual,
                        expected,
                        type_parameters,
                        &mut bindings,
                        &mut const_bindings,
                        type_scope,
                    )))
        });
    // Anonymous shift operands take the typed partner's bare type
    // (`numeric_values.md`). Bind an unbound shift type parameter to that
    // type before checking literal compatibility.
    if matches && shift_partner_landing {
        let partner = match operand_types {
            [OperandType::Reference(known), OperandType::Unknown] => Some((*known, 1usize)),
            [OperandType::Unknown, OperandType::Reference(known)] => Some((*known, 0usize)),
            _ => None,
        };
        if let Some((known, anonymous_slot)) = partner
            && let Some(expected) = normalized_operand_parameters(parameters).nth(anonymous_slot)
            && let TypeReferenceNode::Named { symbol, .. } = program
                .type_reference_table
                .type_reference(expected.type_reference)
            && type_parameters.iter().any(|parameter| {
                parameter.symbol == *symbol
                    && matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Type
                    )
            })
            && !bindings.iter().any(|(bound, _)| bound == symbol)
        {
            let mut carrier = known;
            while let TypeReferenceNode::Constrained { base_type, .. } =
                program.type_reference_table.type_reference(carrier)
            {
                carrier = *base_type;
            }
            if accepts_anonymous_integer_carrier(program, carrier) {
                bindings.push((*symbol, carrier));
            }
        }
    }
    // Check anonymous literals after inference so a type parameter `T` uses
    // the partner's type while a qualified parameter still rejects literals.
    let numeric_operands_match = matches
        && operand_types
            .iter()
            .zip(normalized_operand_parameters(parameters))
            .all(|(actual, expected)| {
                let reference =
                    || plain_parameter_type(program, expected.type_reference, &bindings);
                match actual {
                    OperandType::Reference(_) => true,
                    OperandType::Unknown => reference().is_some_and(|reference| {
                        accepts_anonymous_integer_carrier(program, reference)
                            || program
                                .primitive_type_reference(reference)
                                .is_some_and(|primitive| primitive.accepts_float_literal())
                    }),
                    OperandType::Primitive(actual) => {
                        reference()
                            .and_then(|reference| program.primitive_type_reference(reference))
                            == Some(*actual)
                    }
                }
            });
    if !numeric_operands_match
        || (!bindings.is_empty()
            && !type_parameters.is_empty()
            && !bindings_satisfy_known_multiplicities(program, type_parameters, &bindings))
    {
        return None;
    }
    // Return only bindings learned from these operands, not the trait's own.
    Some(OperatorOperandBindings {
        types: bindings.split_off(supplied),
        constants: const_bindings,
    })
}

fn accepts_anonymous_integer_carrier(program: &TypedTrees, reference: TypeReferenceHandle) -> bool {
    program
        .primitive_type_reference(reference)
        .is_some_and(|primitive| primitive.accepts_integer_literal())
        || matches!(
            program.type_reference_table.type_reference(reference),
            TypeReferenceNode::Named { symbol, .. }
                | TypeReferenceNode::Generic {
                    base_symbol: symbol,
                    ..
                }
                if matches!(
                    program.symbols.builtin_type_atom(*symbol),
                    Some(symbols::BuiltinTypeAtom::Int | symbols::BuiltinTypeAtom::UInt)
                )
        )
}

fn plain_parameter_type(
    program: &TypedTrees,
    expected: TypeReferenceHandle,
    bindings: &[(SymbolHandle, TypeReferenceHandle)],
) -> Option<TypeReferenceHandle> {
    if !has_no_qualifications(program, expected, bindings) {
        return None;
    }
    let projected =
        crate::source_state::static_applications::project_type_operand(program, expected, bindings);
    Some(projected)
}

/// True if `reference` is valid and completely unqualified under `bindings`.
fn has_no_qualifications(
    program: &TypedTrees,
    mut reference: TypeReferenceHandle,
    mut bindings: &[(SymbolHandle, TypeReferenceHandle)],
) -> bool {
    loop {
        if !program.contains_type_reference(reference) {
            return false;
        }
        if !bindings.is_empty() {
            let projected = crate::source_state::static_applications::project_type_operand(
                program, reference, bindings,
            );
            if projected != reference {
                reference = projected;
                bindings = &[];
                continue;
            }
        }
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Reference { referee, .. } => {
                reference = *referee;
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                if !program
                    .type_reference_table
                    .constraint_span(*constraints)
                    .is_some_and(|nodes| nodes.is_empty())
                {
                    return false;
                }
                reference = *base_type;
            }
            _ => match program.layout_storage_arguments(reference) {
                Some(storage) => reference = storage.semantic_type,
                None => return true,
            },
        }
    }
}

/// Checks that `actual` and `expected` have identical qualifications under the
/// inferred bindings (domains and policies cannot be added or dropped silently).
pub(super) fn qualifications_match(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    expected: TypeReferenceHandle,
    bindings: &[(SymbolHandle, TypeReferenceHandle)],
    const_bindings: &[OperatorConstBinding],
) -> bool {
    let mut substitutions = std::borrow::Cow::Borrowed(bindings);
    for binding in const_bindings {
        if let Some(argument) = binding.argument {
            substitutions.to_mut().push((binding.symbol, argument));
        }
    }
    let actual_empty = has_no_qualifications(program, actual, &[]);
    if actual_empty {
        return has_no_qualifications(program, expected, &substitutions);
    }
    if has_no_qualifications(program, expected, &substitutions) {
        return false;
    }
    let Some(actual) = qualification_identity(program, actual, &[]) else {
        return false;
    };
    let Some(expected) = qualification_identity(program, expected, &substitutions) else {
        return false;
    };
    actual == expected
}

type QualificationIdentity = Vec<(
    (u32, u32),
    crate::source_state::type_identity::constraint_identity::NormalizedConstraint,
)>;

/// Returns whether `reference` carries any qualification, or `None` if its
/// type identity cannot be resolved.
pub fn operator_operand_is_qualified(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Option<bool> {
    if has_no_qualifications(program, reference, &[]) {
        return Some(false);
    }
    qualification_identity(program, reference, &[]).map(|identity| !identity.is_empty())
}

fn qualification_identity(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    bindings: &[(SymbolHandle, TypeReferenceHandle)],
) -> Option<QualificationIdentity> {
    use crate::source_state::type_identity::constraint_identity::normalized_constraints;
    use crate::source_state::type_identity::identity_context::{
        SubstitutionSemantics, TypeIdentityContext,
    };
    if !program.contains_type_reference(reference) {
        return None;
    }
    if !bindings.is_empty() {
        let projected = crate::source_state::static_applications::project_type_operand(
            program, reference, bindings,
        );
        // Substituted arguments are already resolved in their own scope.
        if projected != reference {
            return qualification_identity(program, projected, &[]);
        }
    }
    match program.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Reference { referee, .. } => {
            qualification_identity(program, *referee, bindings)
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let mut result = qualification_identity(program, *base_type, bindings)?;
            let nodes = program.type_reference_table.constraint_span(*constraints)?;
            for node in nodes {
                match node {
                    crate::source_state::types::TypeConstraintNode::Named(_) => {
                        return None;
                    }
                    crate::source_state::types::TypeConstraintNode::Domain(domain)
                        if domain.subject
                            == crate::source_state::types::DomainConstraintSubject::Declared
                            && (!program.symbols.symbols().nodes().is_valid(domain.symbol)
                                || program.symbols.get(domain.symbol).kind
                                    != symbols::SymbolKind::Domain) =>
                    {
                        return None;
                    }
                    _ => {}
                }
            }
            let invalid = std::cell::Cell::new(false);
            let context = TypeIdentityContext {
                substitutions: bindings,
                substitution_semantics: SubstitutionSemantics::Simultaneous,
                invalid_index_argument: Some(&invalid),
                invalid_application: Some(&invalid),
                ..Default::default()
            };
            // Keep the nominal domain symbol alongside its normalized meaning
            // so distinct domains with equal arguments never collide.
            result.extend(
                nodes
                    .iter()
                    .zip(normalized_constraints(program, *constraints, &context))
                    .map(|(node, meaning)| {
                        let declaration = match node {
                            crate::source_state::types::TypeConstraintNode::Domain(domain)
                                if domain.subject
                                    == crate::source_state::types::DomainConstraintSubject::Declared =>
                            {
                                domain.symbol
                            }
                            _ => SymbolHandle::invalid(),
                        };
                        (
                            (declaration.arena_index(), declaration.generation()),
                            meaning,
                        )
                    }),
            );
            if invalid.get() {
                return None;
            }
            if result.len() > 1 {
                result.sort_unstable();
                result.dedup();
            }
            Some(result)
        }
        _ => match program.layout_storage_arguments(reference) {
            Some(storage) => qualification_identity(program, storage.semantic_type, bindings),
            None => Some(Vec::new()),
        },
    }
}

fn bindings_satisfy_known_multiplicities(
    program: &TypedTrees,
    parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    bindings: &[(SymbolHandle, TypeReferenceHandle)],
) -> bool {
    parameters.iter().all(|parameter| {
        if !matches!(
            parameter.kind,
            crate::source_state::data::TypeParameterKind::Type
        ) || !parameter.symbol.is_valid()
            || parameter.bounds.multiplicity == language_core::Multiplicity::Affine
        {
            return true;
        }
        let Some((_, actual)) = bindings
            .iter()
            .find(|(symbol, _)| *symbol == parameter.symbol)
        else {
            return true;
        };
        !closed_multiplicity_carrier(program, *actual, 0)
            || program.type_multiplicity(*actual) == parameter.bounds.multiplicity
    })
}

fn closed_multiplicity_carrier(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    depth: usize,
) -> bool {
    if depth >= 64 || !program.contains_type_reference(reference) {
        return false;
    }
    let closed = |reference| closed_multiplicity_carrier(program, reference, depth + 1);
    match program.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Callable { .. } => program
            .runtime_callable_type_identity(
                crate::source_state::type_identity::TypeIdentityRequest::ordinary(reference),
            )
            .is_ok(),
        TypeReferenceNode::Unit => true,
        TypeReferenceNode::Constrained { base_type, .. } => closed(*base_type),
        TypeReferenceNode::Reference {
            referee, lifetime, ..
        } => lifetime.is_none() && closed(*referee),
        TypeReferenceNode::FixedArray { element_type, .. } => {
            program.closed_fixed_array_length(reference).is_some() && closed(*element_type)
        }
        TypeReferenceNode::Slice { element_type } => closed(*element_type),
        TypeReferenceNode::ConstExpression(_) => false,
        TypeReferenceNode::Named { symbol, .. } => {
            if !symbol.is_valid() || program.data_type_parameter_by_symbol(*symbol).is_some() {
                return false;
            }
            if let Some(atom) = program.symbols.builtin_type_atom(*symbol) {
                return symbols::PrimitiveType::from_builtin_atom(atom).is_some();
            }
            let Some(definition) = program.unique_data_definition_by_symbol(*symbol) else {
                return false;
            };
            if let Some(origin) = definition.generic_instance {
                return closed(origin);
            }
            program.data_type_parameters(definition).is_empty()
                && definition.lifetime_parameters.is_empty()
        }
        TypeReferenceNode::Generic {
            base_symbol,
            lifetime_arguments,
            arguments,
            ..
        } => {
            let Some(definition) = program.unique_data_definition_by_symbol(*base_symbol) else {
                return false;
            };
            lifetime_arguments.is_empty()
                && definition.lifetime_parameters.is_empty()
                && closed_multiplicity_arguments(
                    program,
                    program.data_type_parameters(definition),
                    program.type_reference_handles(*arguments),
                    depth + 1,
                )
        }
    }
}

fn closed_multiplicity_arguments(
    program: &TypedTrees,
    parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    arguments: &[TypeReferenceHandle],
    depth: usize,
) -> bool {
    parameters.len() == arguments.len()
        && parameters
            .iter()
            .zip(arguments)
            .all(|(parameter, argument)| {
                if !parameter.symbol.is_valid() || !program.contains_type_reference(*argument) {
                    return false;
                }
                match parameter.kind {
                    crate::source_state::data::TypeParameterKind::Type => {
                        closed_multiplicity_carrier(program, *argument, depth)
                    }
                    crate::source_state::data::TypeParameterKind::Const { .. }
                    | crate::source_state::data::TypeParameterKind::Value { .. } => {
                        program
                            .static_const_literal_from_type_reference(*argument)
                            .is_some()
                            || matches!(
                                program.type_reference_table.type_reference(*argument),
                                TypeReferenceNode::ConstExpression(value)
                                    if matches!(program.expression_table.expression(*value),
                                        crate::source_state::expression::ExpressionNode::Boolean(_))
                            )
                    }
                    _ => false,
                }
            })
}

pub fn scalar_operand_read_type(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    expected: TypeReferenceHandle,
) -> TypeReferenceHandle {
    let TypeReferenceNode::Reference {
        referee, access, ..
    } = program.type_reference_table.type_reference(actual)
    else {
        return actual;
    };
    if !matches!(
        access,
        language_core::ReferenceAccess::Shared | language_core::ReferenceAccess::Mutable
    ) {
        return actual;
    }
    let Some(expected_primitive) = program.primitive_type_reference(expected) else {
        return actual;
    };
    if program.primitive_type_reference(*referee) == Some(expected_primitive) {
        *referee
    } else {
        actual
    }
}

pub fn declared_domain_constraints(
    program: &TypedTrees,
    type_reference: TypeReferenceHandle,
) -> Vec<&crate::source_state::types::DomainConstraint> {
    match program.type_reference_table.type_reference(type_reference) {
        TypeReferenceNode::Reference { referee, .. } => {
            declared_domain_constraints(program, *referee)
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let mut domains = declared_domain_constraints(program, *base_type);
            domains.extend(
                program
                    .type_reference_table
                    .constraints(*constraints)
                    .iter()
                    .filter_map(|constraint| match constraint {
                        crate::source_state::types::TypeConstraintNode::Domain(domain) => {
                            Some(domain)
                        }
                        _ => None,
                    }),
            );
            domains
        }
        _ => program
            .layout_storage_arguments(type_reference)
            .map_or_else(Vec::new, |storage| {
                declared_domain_constraints(program, storage.semantic_type)
            }),
    }
}

fn operator_matches_receiver(
    program: &TypedTrees,
    operator: &OperatorDefinition,
    receiver_type: TypeReferenceHandle,
) -> bool {
    let Some(receiver_parameter) = program.operator_parameters(operator).first() else {
        return false;
    };
    type_reference_matches(
        program,
        receiver_type,
        receiver_parameter.type_reference,
        None,
        program.operator_type_parameters(operator),
        &mut Vec::new(),
        &mut Vec::new(),
    )
}

#[cfg(test)]
pub(crate) mod token_roster_tests;
