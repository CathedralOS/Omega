// Derives byte-sequence predicates (ASCII, UTF-8, no-NUL, non-empty) from
// complete fixed-array default bounds without allocating from unchecked extents.

use semantic_vocabulary::{
    BlockId, ByteSequencePredicate, CanonicalStructuralPathSegment, ContentPlaceVersion,
    IntegerSign, IntegerType, IntegerValue, PlaceId, Proposition, ScalarTerm, ScalarType,
    StructuralPlaceKind, ValueId,
};
use terminal_psi::{
    ArrayExtent, ByteSequencePredicateSet, OperationKind, StructuralAccess, StructuralArgument,
    StructuralPathSegment, StructuralTypeShape, TerminalMachine, TerminalModule,
};

pub(super) fn argument_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    argument: &StructuralArgument,
) -> Option<ByteSequencePredicateSet> {
    if argument.access == StructuralAccess::WriteOnlyBorrow {
        return None;
    }
    let root = machine.structural_place_type(argument.place)?;
    if matches!(
        machine.structural_place(argument.place)?.kind,
        StructuralPlaceKind::Parameter { .. } | StructuralPlaceKind::BlockParameter { .. }
    ) && crate::arrival_parameter(machine, argument.place)?.access
        == StructuralAccess::WriteOnlyBorrow
    {
        return None;
    }
    let carrier = crate::runtime_structural_path_tip(
        module.types.structural_types.iter(),
        root,
        &argument.path,
    )?;
    let length = byte_array_length(module.types.structural_types.iter(), carrier)?;
    let defaults = crate::structural_qualifications::DefaultRequirements::new(
        &module.types.structural_types,
        &module.types.structural_domains,
        machine,
    )
    .ok()?;
    let clauses = defaults.storage(argument.place, &argument.path).ok()?;
    let clauses = clauses
        .iter()
        .map(|required| defaults.clause(required))
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    let mut predicates = consequences_at(length, &[], &clauses);
    for prefix_len in 0..argument.path.len() {
        if !argument.path[prefix_len..]
            .iter()
            .all(|step| matches!(step, StructuralPathSegment::Field(_)))
        {
            continue;
        }
        let Some(enclosing_carrier) = crate::runtime_structural_path_tip(
            module.types.structural_types.iter(),
            root,
            &argument.path[..prefix_len],
        ) else {
            continue;
        };
        let Some((suffix_fields, _)) = crate::canonical_static_projection(
            module.types.structural_types.iter(),
            enclosing_carrier.id,
            &argument.path[prefix_len..],
        ) else {
            continue;
        };
        if let Ok(enclosing) = defaults.storage(argument.place, &argument.path[..prefix_len])
            && let Ok(enclosing_clauses) = enclosing
                .iter()
                .map(|required| defaults.clause(required))
                .collect::<Result<Vec<_>, _>>()
        {
            for fact in consequences_at(length, &suffix_fields, &enclosing_clauses).predicates() {
                predicates.insert(fact);
            }
        }
    }
    Some(predicates)
}

/// Recover byte-sequence predicates for an unmutated fixed byte array at an exact
/// transfer point `(block_id, op_index)`:
/// - An immediately preceding `EstablishScalarArray` whose elements are constant `u8`
///   values establishes every primitive byte predicate holding on those exact bytes.
/// - An immediately preceding `EstablishZeroedStructural` establishes the zero-byte
///   predicates for its literal length.
/// - An `Owned` `BlockParameter` transferred at `op_index == 0` (with zero intervening
///   operations in its block) preserves every predicate established on all incoming edges.
pub(crate) fn immediate_argument_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    block_id: BlockId,
    op_index: u32,
    argument: &StructuralArgument,
) -> Option<ByteSequencePredicateSet> {
    immediate_argument_predicates_bounded(module, machine, block_id, op_index, argument, 16)
}

fn immediate_argument_predicates_bounded(
    module: &TerminalModule,
    machine: &TerminalMachine,
    block_id: BlockId,
    op_index: u32,
    argument: &StructuralArgument,
    remaining_depth: usize,
) -> Option<ByteSequencePredicateSet> {
    if remaining_depth == 0
        || !argument.path.is_empty()
        || !matches!(
            argument.access,
            StructuralAccess::Owned | StructuralAccess::SharedBorrow
        )
    {
        return None;
    }
    let root = machine.structural_place_type(argument.place)?;
    let carrier = crate::runtime_structural_path_tip(
        module.types.structural_types.iter(),
        root,
        &argument.path,
    )?;
    let length = byte_array_length(module.types.structural_types.iter(), carrier)?;
    let place = machine.structural_place(argument.place)?;
    match place.kind {
        StructuralPlaceKind::OperationResult { producer, .. } => {
            let block = machine.block(&block_id)?;
            let last_index = usize::try_from(op_index).ok()?.checked_sub(1)?;
            let operation = block.operations.get(last_index)?;
            if operation.id != producer {
                return None;
            }
            match &operation.kind {
                OperationKind::EstablishScalarArray { elements }
                    if u64::try_from(elements.len()).ok() == Some(length) =>
                {
                    let bytes = constant_byte_elements(machine, elements)?;
                    Some(ByteSequencePredicateSet::holding(&bytes))
                }
                OperationKind::EstablishZeroedStructural {} => {
                    let mut predicates = ByteSequencePredicateSet::EMPTY;
                    predicates.insert(ByteSequencePredicate::AsciiOnly);
                    predicates.insert(ByteSequencePredicate::ValidUtf8);
                    if length == 0 {
                        predicates.insert(ByteSequencePredicate::NoNul);
                    } else {
                        predicates.insert(ByteSequencePredicate::NonEmpty);
                    }
                    Some(predicates)
                }
                OperationKind::StructuralLeafCopy { source, path } if path.is_empty() => {
                    let copied = StructuralArgument {
                        place: *source,
                        path: terminal_psi::ThinList::new(),
                        access: StructuralAccess::SharedBorrow,
                    };
                    let mut supplied = argument_predicates(module, machine, &copied)
                        .unwrap_or(ByteSequencePredicateSet::EMPTY);
                    if let Some(immediate) = immediate_argument_predicates_bounded(
                        module,
                        machine,
                        block_id,
                        u32::try_from(last_index).ok()?,
                        &copied,
                        remaining_depth - 1,
                    ) {
                        for fact in immediate.predicates() {
                            supplied.insert(fact);
                        }
                    }
                    (!supplied.is_empty()).then_some(supplied)
                }
                _ => None,
            }
        }
        StructuralPlaceKind::BlockParameter {
            block: parameter_block,
            position,
        } if parameter_block == block_id && op_index == 0 => {
            let parameter = crate::arrival_parameter(machine, argument.place)?;
            if parameter.access != StructuralAccess::Owned {
                return None;
            }
            let mut common: Option<ByteSequencePredicateSet> = None;
            for predecessor in &machine.blocks {
                let predecessor_end = u32::try_from(predecessor.operations.len()).ok()?;
                for (_, target, arguments) in predecessor.terminator.successor_edge_transfers() {
                    if target != parameter_block {
                        continue;
                    }
                    let incoming = arguments.get(position as usize)?;
                    let mut supplied = argument_predicates(module, machine, incoming)
                        .unwrap_or(ByteSequencePredicateSet::EMPTY);
                    if let Some(immediate) = immediate_argument_predicates_bounded(
                        module,
                        machine,
                        predecessor.id,
                        predecessor_end,
                        incoming,
                        remaining_depth - 1,
                    ) {
                        for fact in immediate.predicates() {
                            supplied.insert(fact);
                        }
                    }
                    common = Some(match common {
                        None => supplied,
                        Some(previous) => {
                            let mut shared = ByteSequencePredicateSet::EMPTY;
                            for fact in ByteSequencePredicate::ALL {
                                let mut single = ByteSequencePredicateSet::EMPTY;
                                single.insert(fact);
                                if previous.implies(single) && supplied.implies(single) {
                                    shared.insert(fact);
                                }
                            }
                            shared
                        }
                    });
                }
            }
            common
        }
        _ => None,
    }
}

fn constant_byte_elements(machine: &TerminalMachine, elements: &[ValueId]) -> Option<Vec<u8>> {
    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).ok()?);
    let mut constants: Vec<(ValueId, u8)> = Vec::new();
    for operation in machine.operations() {
        if let OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(value),
        } = operation.kind
            && let Some(result) = operation.result.scalar_ref()
            && result.scalar_type == u8_scalar
            && let Ok(byte) = u8::try_from(value)
        {
            constants.push((result.id, byte));
        }
    }
    if constants.len() > 1 && !constants.is_sorted_by_key(|(id, _)| *id) {
        constants.sort_unstable_by_key(|(id, _)| *id);
    }
    let mut bytes = Vec::with_capacity(elements.len());
    for element in elements {
        let index = constants
            .binary_search_by_key(element, |(id, _)| *id)
            .ok()?;
        bytes.push(constants[index].1);
    }
    Some(bytes)
}

fn byte_array_length<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    carrier: &terminal_psi::StructuralTypeDeclaration,
) -> Option<u64> {
    let StructuralTypeShape::FixedArray {
        length: ArrayExtent::Literal(length),
        ..
    } = carrier.shape
    else {
        return None;
    };
    crate::byte_predicate_carrier(types, carrier.id).then_some(length)
}

pub(super) fn referenced_array_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    operation: &terminal_psi::Operation,
    source: &StructuralArgument,
) -> Option<ByteSequencePredicateSet> {
    if !source.path.contains(&StructuralPathSegment::Referent) {
        return None;
    }
    let root = machine.structural_place_type(source.place)?;
    let types = analysis.type_index();
    let carrier = crate::runtime_structural_path_tip(types, root, &source.path)?;
    let length = byte_array_length(types, carrier)?;
    let carrier_id = carrier.id;
    let (block, index) = machine.blocks.iter().find_map(|block| {
        block
            .operations
            .iter()
            .position(|candidate| candidate.id == operation.id)
            .map(|index| (block.id, index))
    })?;
    // A cast may hide the array's domains. Use the memberships still held
    // by its actual backing when the shared view is formed.
    let contract = analysis
        .payload_history(module, machine)
        .current_selected_payload_facts_in(
            analysis,
            (block, u32::try_from(index).ok()?),
            source.place,
            &source.path,
        )
        .ok()?;
    if contract.carrier != carrier_id {
        return None;
    }
    let clauses = contract
        .qualifications
        .iter()
        .filter_map(|id| module.structural_domain(*id))
        .filter(|domain| {
            domain.carrier == carrier_id
                && domain.complete_predicate_theory
                && domain.content_projection.is_none()
        })
        .filter_map(|domain| {
            crate::structural_qualifications::default_domain_clause(
                &module.types.structural_types,
                domain,
            )
            .ok()
        })
        .collect::<Vec<_>>();
    Some(consequences(length, &clauses))
}

// Only conjunctions expose unconditional facts. Keep one continuation per
// nested sibling list, so a flat list needs no traversal allocation.
fn conjuncts(clauses: &[Proposition]) -> impl Iterator<Item = &Proposition> {
    let mut remaining = clauses;
    let mut parents = Vec::new();
    std::iter::from_fn(move || {
        loop {
            let Some((clause, rest)) = remaining.split_first() else {
                remaining = parents.pop()?;
                continue;
            };
            remaining = rest;
            if let Proposition::Conjunction(parts) = clause {
                if !rest.is_empty() {
                    parents.push(rest);
                }
                remaining = parts;
            } else {
                return Some(clause);
            }
        }
    })
}

fn consequences(length: u64, clauses: &[Proposition]) -> ByteSequencePredicateSet {
    consequences_at(length, &[], clauses)
}

fn consequences_at(
    length: u64,
    field_prefix: &[CanonicalStructuralPathSegment],
    clauses: &[Proposition],
) -> ByteSequencePredicateSet {
    let mut predicates = ByteSequencePredicateSet::EMPTY;
    if length == 0 {
        predicates = ByteSequencePredicateSet::holding(&[]);
    } else {
        predicates.insert(ByteSequencePredicate::NonEmpty);
    }
    if clauses.is_empty() {
        return predicates;
    }

    // One clause can bound at most one cell. Never allocate from an
    // unchecked array extent, even when the clauses are nested.
    let mut inline = [0u8; 64];
    let mut storage;
    let cells: &mut [u8] = match usize::try_from(length) {
        Ok(count) if count <= inline.len() => &mut inline[..count],
        Ok(count) if count <= clauses.len() || conjuncts(clauses).take(count).count() == count => {
            storage = vec![0u8; count];
            &mut storage
        }
        _ => &mut [],
    };
    let ascii = ByteSequencePredicate::AsciiOnly.mask_bit();
    let no_nul = ByteSequencePredicate::NoNul.mask_bit();
    let subject = PlaceId::new(1).expect("self is nonzero");
    let field = |term: &ScalarTerm| {
        let ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root,
            path,
            scalar_type,
        } = term
        else {
            return None;
        };
        if *root != subject
            || scalar_type.sign() != IntegerSign::Unsigned
            || scalar_type.bits() != Some(8)
        {
            return None;
        }
        if path.len() != field_prefix.len() + 1 || !path.starts_with(field_prefix) {
            return None;
        }
        match path.last() {
            Some(CanonicalStructuralPathSegment::FixedIndex(index)) if *index < length => {
                usize::try_from(*index).ok()
            }
            _ => None,
        }
    };
    let literal = |term: &ScalarTerm| {
        let ScalarTerm::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(value),
        } = term
        else {
            return None;
        };
        (scalar_type.sign() == IntegerSign::Unsigned && scalar_type.bits() == Some(8))
            .then(|| u8::try_from(*value).ok())
            .flatten()
    };
    for clause in conjuncts(clauses) {
        let (left, right, equality) = match clause {
            Proposition::LessOrEqual(left, right) => (left, right, false),
            Proposition::Equal(left, right) => (left, right, true),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::LessThan(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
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
            | Proposition::ModelSpecificWritten { .. } => continue,
        };
        if equality {
            let asserted = match (left, right) {
                (
                    ScalarTerm::ByteSequencePredicate {
                        predicate,
                        root,
                        path,
                    },
                    ScalarTerm::Boolean(true),
                )
                | (
                    ScalarTerm::Boolean(true),
                    ScalarTerm::ByteSequencePredicate {
                        predicate,
                        root,
                        path,
                    },
                ) if *root == subject && path.is_empty() => Some(*predicate),
                _ => None,
            };
            if let Some(predicate) = asserted {
                predicates.insert(predicate);
            }
        }
        if cells.is_empty() {
            continue;
        }
        let (index, low, high) = if let (Some(index), Some(value)) = (field(left), literal(right)) {
            (index, if equality { value } else { 0 }, value)
        } else if let (Some(value), Some(index)) = (literal(left), field(right)) {
            (index, value, if equality { value } else { u8::MAX })
        } else {
            continue;
        };
        // A tighter bound can only add evidence, even across separate clauses.
        let cell = &mut cells[index];
        if high.is_ascii() {
            *cell |= ascii;
        }
        if low != 0 {
            *cell |= no_nul;
        }
    }
    if let Some(common) = cells.iter().copied().reduce(|left, right| left & right) {
        if common & ascii != 0 {
            predicates.insert(ByteSequencePredicate::AsciiOnly);
            predicates.insert(ByteSequencePredicate::ValidUtf8);
        }
        if common & no_nul != 0 {
            predicates.insert(ByteSequencePredicate::NoNul);
        }
    }
    predicates
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerType;

    fn bound(index: u64, high: u8) -> Proposition {
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        Proposition::LessOrEqual(
            ScalarTerm::IntegerField {
                version: ContentPlaceVersion::Current,
                root: PlaceId::new(1).unwrap(),
                path: vec![CanonicalStructuralPathSegment::FixedIndex(index)],
                scalar_type: byte,
            },
            ScalarTerm::integer(byte, IntegerValue::Unsigned(u128::from(high))).unwrap(),
        )
    }

    #[test]
    fn intersect_cell_facts_after_combining_bounds_in_any_order() {
        let lower = |index, low| {
            let mut clause = bound(index, low);
            let Proposition::LessOrEqual(field, literal) = &mut clause else {
                unreachable!()
            };
            std::mem::swap(field, literal);
            clause
        };
        let mut clauses = [
            lower(1, 1),
            bound(0, 127),
            Proposition::Conjunction(vec![bound(1, 128), lower(0, 1)]),
            bound(0, 255),
            bound(2, 0),
        ];
        assert_eq!(consequences(2, &clauses).bits(), 10);
        clauses[3] = bound(1, 127);
        assert_eq!(consequences(2, &clauses).bits(), 15);
        clauses.reverse();
        assert_eq!(consequences(2, &clauses).bits(), 15);
        assert_eq!(consequences(3, &clauses).bits(), 13);
        assert_eq!(consequences(4, &clauses).bits(), 8);
        assert_eq!(consequences(0, &clauses).bits(), 7);
        assert_eq!(consequences(0, &[]).bits(), 7);
    }

    #[test]
    fn nested_bounds_cross_inline_capacity_and_preserve_assertions() {
        let asserted = Proposition::Equal(
            ScalarTerm::Boolean(true),
            ScalarTerm::byte_sequence_predicate(
                ByteSequencePredicate::NoNul,
                PlaceId::new(1).unwrap(),
                Vec::new(),
            ),
        );
        let clauses = [
            Proposition::Conjunction((0..65).rev().map(|index| bound(index, 127)).collect()),
            asserted,
        ];
        assert_eq!(consequences(65, &clauses).bits(), 15);
        assert_eq!(consequences(66, &clauses).bits(), 10);
        assert_eq!(consequences(u64::MAX, &clauses).bits(), 10);
    }

    #[test]
    fn only_required_bounds_on_every_cell_establish_ascii() {
        let clauses = vec![Proposition::Conjunction(vec![bound(0, 126), bound(1, 127)])];
        let expected = consequences(2, &clauses);
        assert!(
            expected
                .predicates()
                .any(|predicate| predicate == ByteSequencePredicate::AsciiOnly)
        );
        assert!(
            expected
                .predicates()
                .any(|predicate| predicate == ByteSequencePredicate::ValidUtf8)
        );
        assert!(
            !expected
                .predicates()
                .any(|predicate| predicate == ByteSequencePredicate::NoNul)
        );
        for clauses in [
            vec![bound(0, 127)],
            vec![bound(0, 127), bound(1, 128)],
            vec![Proposition::Disjunction(vec![bound(0, 127), bound(1, 127)])],
            vec![Proposition::Implication {
                premise: Box::new(bound(0, 127)),
                conclusion: Box::new(bound(1, 127)),
            }],
        ] {
            assert!(
                !consequences(2, &clauses)
                    .predicates()
                    .any(|predicate| predicate == ByteSequencePredicate::AsciiOnly)
            );
        }
        let asserted = |root| {
            Proposition::Equal(
                ScalarTerm::byte_sequence_predicate(
                    ByteSequencePredicate::AsciiOnly,
                    root,
                    Vec::new(),
                ),
                ScalarTerm::Boolean(true),
            )
        };
        assert!(
            consequences(2, &[asserted(PlaceId::new(1).unwrap())])
                .predicates()
                .any(|predicate| predicate == ByteSequencePredicate::AsciiOnly)
        );
        assert!(
            !consequences(2, &[asserted(PlaceId::new(2).unwrap())])
                .predicates()
                .any(|predicate| predicate == ByteSequencePredicate::AsciiOnly)
        );
        // A received extent cannot cause extent-sized scratch allocation.
        assert!(
            !consequences(u64::MAX, &clauses)
                .predicates()
                .any(|predicate| predicate == ByteSequencePredicate::AsciiOnly)
        );
    }
}
