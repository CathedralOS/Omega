// Tracks per-block invariant rows and defines join-parameter scope, place/value availability, and proposition projection/renaming.

use semantic_vocabulary::{
    BlockId, EdgeId, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralPlaceKind, ValueId,
};
use terminal_check_tables::values::{Justification, KnowledgeRow, ValueOrigin};
use terminal_check_tables::{FactId, KnowledgeId, MachineTables, ProgramPoint};
use terminal_psi::{ScalarBlockInvariant, SuccessorEdge, TerminalMachine, Terminator};

use crate::arrivals::block;
use crate::graph::Graph;

/// The arguments an edge passes to its destination, and that destination.
pub(super) fn arrival(terminator: &Terminator, edge: EdgeId) -> Option<(BlockId, &[ValueId])> {
    fn successor(successor: &SuccessorEdge, edge: EdgeId) -> Option<(BlockId, &[ValueId])> {
        (successor.edge == edge).then_some((successor.target, successor.arguments.as_slice()))
    }
    match terminator {
        Terminator::Jump {
            edge: jump,
            target,
            arguments,
            ..
        } if *jump == edge => Some((*target, arguments.as_slice())),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => successor(when_true, edge).or_else(|| successor(when_false, edge)),
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Jump { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => None,
    }
}

/// The first invariant row and the mandatory predicate for each block in this check.
/// Row IDs stay stable as inference strengthens a predicate or a wave weakens it.
pub(crate) struct BlockPredicates<'a> {
    blocks: Vec<BlockPredicate<'a>>, // Indexed by dense block slot (BlockId - 1).
    pub(super) truth: FactId,        // Interned Proposition::Truth in the current MachineTables.
}

#[derive(Clone, Default)]
struct BlockPredicate<'a> {
    row: Option<KnowledgeId>, // First BlockInvariant knowledge row for this block; stable across weakening.
    required: Option<FactId>, // Mandatory declared predicate floor; defaults to truth if absent.
    authored: Option<&'a ScalarBlockInvariant>, // First authored invariant row for this block, if any.
}

pub(super) fn block_position(block: BlockId) -> usize {
    usize::try_from(block.get() - 1).unwrap_or(usize::MAX)
}

impl<'a> BlockPredicates<'a> {
    pub(super) fn new(block_count: usize, tables: &mut MachineTables) -> Self {
        let mut index = Self {
            blocks: vec![BlockPredicate::default(); block_count],
            truth: tables.propositions.intern(Proposition::Truth),
        };
        if !index.blocks.is_empty() {
            for (id, row) in tables.knowledge.iter() {
                index.record_row(id, row.justification);
            }
        }
        index
    }

    pub(super) fn record_authored(&mut self, invariant: &'a ScalarBlockInvariant) {
        if let Some(entry) = self.blocks.get_mut(block_position(invariant.header)) {
            entry.authored.get_or_insert(invariant);
        }
    }

    pub(super) fn record_row(&mut self, id: KnowledgeId, justification: Justification) {
        if let Justification::BlockInvariant { block } = justification
            && let Some(entry) = self.blocks.get_mut(block_position(block))
        {
            entry.row.get_or_insert(id);
        }
    }

    pub(super) fn append(
        &mut self,
        tables: &mut MachineTables,
        block: BlockId,
        proposition: FactId,
    ) -> KnowledgeId {
        let justification = Justification::BlockInvariant { block };
        let id = tables.knowledge.push(KnowledgeRow {
            proposition,
            available_from: ProgramPoint::BlockEntry(block),
            justification,
            premises: Vec::new(),
        });
        self.record_row(id, justification);
        id
    }

    pub(super) fn row(&self, block: BlockId) -> Option<KnowledgeId> {
        self.blocks.get(block_position(block))?.row
    }

    pub(super) fn authored(&self, block: BlockId) -> Option<&'a ScalarBlockInvariant> {
        self.blocks.get(block_position(block))?.authored
    }

    pub(super) fn record_required(&mut self, block: BlockId, proposition: FactId) {
        if let Some(entry) = self.blocks.get_mut(block_position(block)) {
            entry.required.get_or_insert(proposition);
        }
    }

    pub(super) fn required(&self, block: BlockId) -> FactId {
        self.blocks
            .get(block_position(block))
            .and_then(|entry| entry.required)
            .unwrap_or(self.truth)
    }

    pub(super) fn can_weaken(&self, tables: &MachineTables, block: BlockId) -> bool {
        self.row(block)
            .and_then(|row| tables.knowledge.get(row))
            .is_some_and(|row| {
                row.proposition != self.required(block)
                    && tables.propositions.value_inputs(row.proposition).is_some()
            })
    }

    /// Saved facts can be restored into a different proposition table.
    pub(super) fn declarations(&self, tables: &MachineTables) -> Vec<(BlockId, Proposition)> {
        self.blocks
            .iter()
            .enumerate()
            .filter_map(|(position, entry)| {
                let predicate = tables
                    .propositions
                    .get(entry.required?)
                    .expect("required predicate interned in this check");
                Some((
                    BlockId::new(position as u64 + 1).expect("dense block"),
                    predicate,
                ))
            })
            .collect()
    }
}

/// Fallback for forming a single goal outside the join-checking pass.
pub(super) fn predicate_row(tables: &MachineTables, block: BlockId) -> Option<KnowledgeId> {
    tables
        .knowledge
        .iter()
        .find(|(_, row)| row.justification == Justification::BlockInvariant { block })
        .map(|(row, _)| row)
}

/// Whether the inferred predicate uses values bound on every arrival.
/// A dominating block parameter is already bound when the join runs, and
/// any use the join dominates must revisit the join after a new binding.
/// The authored invariant roster keeps its scope in `arrivals::admit`.
///
/// `entry_reads` are results of reads at the top of the join, before any
/// write of the block. Each is fixed when control arrives, like a parameter,
/// so the predicate may name it although the read runs after the entry.
fn contains_structural_proposition(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            parts.iter().any(contains_structural_proposition)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            contains_structural_proposition(premise) || contains_structural_proposition(conclusion)
        }
        Proposition::Atom(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_) => true,
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

pub(super) fn in_scope_indexed(
    lowered: &TerminalMachine,
    tables: &MachineTables,
    dominating_bindings: Option<&Graph>,
    block: BlockId,
    entry_reads: &[ValueId],
    proposition: &Proposition,
    value_scope_table: &mut Vec<u8>,
) -> bool {
    let mut inside = true;
    let scalar_only = proposition.visit_value_ids(|value| {
        if !inside {
            return;
        }
        let slot = usize::try_from(value.get() - 1).unwrap_or(usize::MAX);
        if slot < value_scope_table.len() {
            let state = value_scope_table[slot];
            if state != 0 {
                inside = state == 2;
                return;
            }
        }
        let ok = entry_reads.contains(&value)
            || available_value(lowered, tables, dominating_bindings, block, value);
        if slot != usize::MAX {
            if slot >= value_scope_table.len() {
                value_scope_table.resize(slot + 1, 0);
            }
            value_scope_table[slot] = if ok { 2 } else { 1 };
        }
        inside = ok;
    });
    if !inside || scalar_only {
        return inside;
    }
    proposition.visit_scalar_terms(|term| {
        if !inside {
            return;
        }
        if let semantic_vocabulary::scalar_term_predicate_quint_pattern!(root, ..)
        | ScalarTerm::StructuralRead { root, .. } = term
        {
            inside = available_place(lowered, dominating_bindings, block, *root);
        }
    });
    inside && !contains_structural_proposition(proposition)
}

pub(super) fn in_scope(
    lowered: &TerminalMachine,
    tables: &MachineTables,
    dominating_bindings: Option<&Graph>,
    block: BlockId,
    entry_reads: &[ValueId],
    proposition: &Proposition,
) -> bool {
    let mut inside = true;
    let scalar_only = proposition.visit_value_ids(|value| {
        if !inside {
            return;
        }
        inside = entry_reads.contains(&value)
            || available_value(lowered, tables, dominating_bindings, block, value);
    });
    if !inside || scalar_only {
        return inside;
    }
    proposition.visit_scalar_terms(|term| {
        if !inside {
            return;
        }
        if let semantic_vocabulary::scalar_term_predicate_quint_pattern!(root, ..)
        | ScalarTerm::StructuralRead { root, .. } = term
        {
            inside = available_place(lowered, dominating_bindings, block, *root);
        }
    });
    // Structural propositions have no scalar-term traversal. They are not
    // candidates for this scalar arrival protocol, even when they name no
    // ValueId that the check above could reject.
    inside && !contains_structural_proposition(proposition)
}

/// A raw storage term needs an actual formal at a binding that is in scope.
/// An operation-created or branch-local place cannot become a destination
/// fact merely because visiting its term finds no scalar IDs.
fn available_place(
    lowered: &TerminalMachine,
    dominating_bindings: Option<&Graph>,
    destination: BlockId,
    place: PlaceId,
) -> bool {
    let Some(root) = usize::try_from(place.get() - 1)
        .ok()
        .and_then(|position| lowered.structural_places.get(position))
        .filter(|root| root.id == place)
    else {
        return false;
    };
    let (formals, position) = match root.kind {
        StructuralPlaceKind::Parameter { position } => {
            (lowered.structural_parameters.as_slice(), position)
        }
        StructuralPlaceKind::BlockParameter {
            block: owner,
            position,
        } if owner == destination
            || dominating_bindings.is_some_and(|graph| {
                graph
                    .dominates(
                        ProgramPoint::BlockEntry(owner),
                        ProgramPoint::BlockEntry(destination),
                    )
                    .is_ok_and(|dominates| dominates)
            }) =>
        {
            let Some(owner) = block(lowered, owner) else {
                return false;
            };
            (owner.structural_parameters.as_slice(), position)
        }
        StructuralPlaceKind::BlockParameter { .. }
        | StructuralPlaceKind::Result
        | StructuralPlaceKind::OperationResult { .. }
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => return false,
    };
    usize::try_from(position)
        .ok()
        .and_then(|position| formals.get(position))
        .is_some_and(|formal| formal.place == place && formal.position == position)
}

/// An arrival may name a dominating integer or float, the case at an established
/// storage boundary, or a dominating Boolean whose identity is not defined by
/// a pure scalar comparison (an external call, a byte-view comparison or
/// predicate, or a read of a Boolean field). Pure scalar comparisons expand
/// directly into facts about their operands so joins do not accumulate
/// redundant intermediate Boolean alternatives.
pub(super) fn available_value(
    lowered: &TerminalMachine,
    tables: &MachineTables,
    dominating_bindings: Option<&Graph>,
    block: BlockId,
    value: ValueId,
) -> bool {
    let dominates = |point: ProgramPoint| {
        dominating_bindings.is_some_and(|graph| {
            graph
                .dominates(point, ProgramPoint::BlockEntry(block))
                .is_ok_and(|dominates| dominates)
        })
    };
    match tables
        .values
        .get(value)
        .map(|row| (row.origin, row.scalar_type))
    {
        Some((ValueOrigin::MachineParameter { .. }, _)) => true,
        Some((
            ValueOrigin::StorageContent { place, after: None }
            | ValueOrigin::StorageCase {
                place, after: None, ..
            },
            _,
        )) => match crate::places::content_root_kind(lowered, tables, place) {
            Some(StructuralPlaceKind::Parameter { .. }) => true,
            Some(StructuralPlaceKind::BlockParameter { block: owner, .. }) => {
                owner == block || dominates(ProgramPoint::BlockEntry(owner))
            }
            _ => false,
        },
        Some((ValueOrigin::Operation(operation), ScalarType::Boolean)) => {
            let point = ProgramPoint::AfterOperation(operation);
            dominates(point)
                && dominating_bindings
                    .and_then(|graph| graph.locate(point).ok())
                    .and_then(|(owner, after)| {
                        crate::arrivals::block(lowered, owner)?
                            .operations
                            .get(after.checked_sub(1)?)
                    })
                    .is_some_and(|operation| {
                        operation.kind.external_reach().is_some()
                            || matches!(
                                operation.kind,
                                terminal_psi::OperationKind::ByteSequenceEqual { .. }
                                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                                    | terminal_psi::OperationKind::BooleanStructuralField { .. }
                            )
                    })
        }
        Some((ValueOrigin::BlockParameter { block: owner, .. }, _)) => {
            owner == block || dominates(ProgramPoint::BlockEntry(owner))
        }
        Some((
            ValueOrigin::StorageCase {
                after: Some(operation),
                ..
            },
            ScalarType::Boolean,
        ))
        | Some((
            ValueOrigin::Operation(operation),
            ScalarType::Integer(_) | ScalarType::IeeeFloat(_),
        ))
        | Some((
            ValueOrigin::StorageContent {
                after: Some(operation),
                ..
            },
            ScalarType::Integer(_) | ScalarType::IeeeFloat(_),
        )) => dominates(ProgramPoint::AfterOperation(operation)),
        _ => false,
    }
}

pub(crate) fn connective(mut parts: Vec<Proposition>, conjunction: bool) -> Proposition {
    let (unit, zero) = if conjunction {
        (Proposition::Truth, Proposition::Falsehood)
    } else {
        (Proposition::Falsehood, Proposition::Truth)
    };
    if parts.is_empty() {
        return unit;
    }
    if parts.len() == 1 {
        let only = &parts[0];
        if *only == zero {
            return zero;
        }
        if *only == unit {
            return unit;
        }
        let is_nested_same = (conjunction && matches!(only, Proposition::Conjunction(_)))
            || (!conjunction && matches!(only, Proposition::Disjunction(_)));
        if !is_nested_same {
            return parts.pop().unwrap_or(unit);
        }
    }
    let mut flat = Vec::with_capacity(parts.len());
    let mut pending = parts;
    while let Some(mut part) = pending.pop() {
        if part == zero {
            return zero;
        }
        if part == unit {
            continue;
        }
        match &mut part {
            Proposition::Conjunction(nested) if conjunction => {
                pending.extend(std::mem::take(nested));
            }
            Proposition::Disjunction(nested) if !conjunction => {
                pending.extend(std::mem::take(nested));
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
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
            | Proposition::ModelSpecificWritten { .. } => flat.push(part),
        }
    }
    if flat.len() > 1 {
        if !flat.is_sorted() {
            flat.sort_unstable();
        }
        flat.dedup();
    }
    match flat.len() {
        0 => unit,
        1 => flat.pop().unwrap_or(unit),
        _ => {
            if flat.capacity() > 2 * flat.len() {
                flat.shrink_to_fit();
            }
            if conjunction {
                Proposition::Conjunction(flat)
            } else {
                Proposition::Disjunction(flat)
            }
        }
    }
}

/// Two-pointer O(S + L) sorted intersection matching `control_flow/joins/scope.omg`.
/// Retains entries of strictly sorted `shared` that also appear in sorted `leaves`.
fn intersect_sorted_refs<'a>(shared: &mut Vec<&'a Proposition>, leaves: &[&'a Proposition]) {
    let mut shared_read = 0usize;
    let mut shared_write = 0usize;
    let mut leaf_read = 0usize;
    let shared_len = shared.len();
    let leaf_len = leaves.len();
    while shared_read < shared_len && leaf_read < leaf_len {
        match shared[shared_read].cmp(leaves[leaf_read]) {
            std::cmp::Ordering::Equal => {
                shared[shared_write] = shared[shared_read];
                shared_write += 1;
                shared_read += 1;
                leaf_read += 1;
            }
            std::cmp::Ordering::Less => {
                shared_read += 1;
            }
            std::cmp::Ordering::Greater => {
                leaf_read += 1;
            }
        }
    }
    shared.truncate(shared_write);
}

/// State what every arrival proves before the alternatives. The prover can
/// then use a common fact without splitting on how control reached the block.
pub(crate) fn joined_predicate(arrivals: Vec<Proposition>) -> Proposition {
    let mut joined = connective(arrivals, false);
    let arms = match &mut joined {
        Proposition::Disjunction(arms) if arms.len() >= 2 => std::mem::take(arms),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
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
        | Proposition::ModelSpecificWritten { .. } => return joined,
    };
    fn conjuncts<'a>(predicate: &'a Proposition, leaves: &mut Vec<&'a Proposition>) {
        match predicate {
            Proposition::Conjunction(parts) => {
                for part in parts {
                    conjuncts(part, leaves);
                }
            }
            leaf @ Proposition::Truth
            | leaf @ Proposition::Falsehood
            | leaf @ Proposition::Atom(_)
            | leaf @ Proposition::CpuSupports(_)
            | leaf @ Proposition::Equal(..)
            | leaf @ Proposition::LessThan(..)
            | leaf @ Proposition::LessOrEqual(..)
            | leaf @ Proposition::IntegerMathEqual(..)
            | leaf @ Proposition::IntegerMathLessThan(..)
            | leaf @ Proposition::IntegerMathLessOrEqual(..)
            | leaf @ Proposition::IeeeFloatComparison { .. }
            | leaf @ Proposition::ScalarIeeeFloatComparison { .. }
            | leaf @ Proposition::StructuralCaseMembership { .. }
            | leaf @ Proposition::Disjunction(_)
            | leaf @ Proposition::Implication { .. }
            | leaf @ Proposition::ContentConservation(_)
            | leaf @ Proposition::FloatIntegerConversion(_)
            | leaf @ Proposition::IeeeFloatIntegerExact { .. }
            | leaf @ Proposition::IntegerIeeeFloatExact { .. }
            | leaf @ Proposition::DeclarationIdentity(_)
            | leaf @ Proposition::IsMere(_)
            | leaf @ Proposition::Squash(_)
            | leaf @ Proposition::Boxed(_)
            | leaf @ Proposition::Universal { .. }
            | leaf @ Proposition::PortWritten { .. }
            | leaf @ Proposition::ModelSpecificWritten { .. } => leaves.push(leaf),
        }
    }

    fn residual(mut predicate: Proposition, common: &[Proposition]) -> Proposition {
        match &mut predicate {
            Proposition::Conjunction(parts) => connective(
                std::mem::take(parts)
                    .into_iter()
                    .map(|part| residual(part, common))
                    .collect(),
                true,
            ),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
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
            | Proposition::ModelSpecificWritten { .. } => {
                if common.binary_search(&predicate).is_ok() {
                    Proposition::Truth
                } else {
                    predicate
                }
            }
        }
    }

    let mut shared = Vec::new();
    conjuncts(&arms[0], &mut shared);
    if shared.len() > 1 {
        if !shared.is_sorted() {
            shared.sort_unstable();
        }
        shared.dedup();
    }
    let mut leaves = Vec::new();
    for arm in &arms[1..] {
        leaves.clear();
        conjuncts(arm, &mut leaves);
        if leaves.len() > 1 && !leaves.is_sorted() {
            leaves.sort_unstable();
        }
        intersect_sorted_refs(&mut shared, &leaves);
        if shared.is_empty() {
            return Proposition::Disjunction(arms);
        }
    }
    let mut common: Vec<_> = shared.into_iter().cloned().collect();
    let alternatives = arms.into_iter().map(|arm| residual(arm, &common)).collect();
    common.push(connective(alternatives, false));
    connective(common, true)
}

/// Forget atoms whose values cannot cross this boundary. Both connectives
/// are monotone: replacing an unavailable atom with `Truth` weakens the
/// predicate, including inside a disjunction. Dropping a disjunct instead
/// would strengthen it and incorrectly lose a possible arrival.
pub(crate) fn project(
    mut proposition: Proposition,
    atom: &mut impl FnMut(Proposition) -> Option<Proposition>,
) -> Proposition {
    let conjunction = matches!(proposition, Proposition::Conjunction(_));
    match proposition {
        Proposition::Conjunction(ref mut parts) | Proposition::Disjunction(ref mut parts) => {
            let mut projected = Vec::with_capacity(parts.len());
            for part in std::mem::take(parts) {
                let result = project(part, atom);
                if (conjunction && result == Proposition::Falsehood)
                    || (!conjunction && result == Proposition::Truth)
                {
                    return result;
                }
                projected.push(result);
            }
            connective(projected, conjunction)
        }
        other @ Proposition::Truth
        | other @ Proposition::Falsehood
        | other @ Proposition::Atom(_)
        | other @ Proposition::CpuSupports(_)
        | other @ Proposition::Equal(..)
        | other @ Proposition::LessThan(..)
        | other @ Proposition::LessOrEqual(..)
        | other @ Proposition::IntegerMathEqual(..)
        | other @ Proposition::IntegerMathLessThan(..)
        | other @ Proposition::IntegerMathLessOrEqual(..)
        | other @ Proposition::IeeeFloatComparison { .. }
        | other @ Proposition::ScalarIeeeFloatComparison { .. }
        | other @ Proposition::StructuralCaseMembership { .. }
        | other @ Proposition::Implication { .. }
        | other @ Proposition::ContentConservation(_)
        | other @ Proposition::FloatIntegerConversion(_)
        | other @ Proposition::IeeeFloatIntegerExact { .. }
        | other @ Proposition::IntegerIeeeFloatExact { .. }
        | other @ Proposition::DeclarationIdentity(_)
        | other @ Proposition::IsMere(_)
        | other @ Proposition::Squash(_)
        | other @ Proposition::Boxed(_)
        | other @ Proposition::Universal { .. }
        | other @ Proposition::PortWritten { .. }
        | other @ Proposition::ModelSpecificWritten { .. } => {
            atom(other).unwrap_or(Proposition::Truth)
        }
    }
}

/// Rename scalar identities simultaneously. Storage observations retain
/// their subject and are resolved at the actual arrival point.
pub(super) fn rename(
    proposition: Proposition,
    renaming: &[(ValueId, ValueId)],
) -> Result<Proposition, &'static str> {
    if renaming.is_empty()
        || !proposition.any_value_id(|value| {
            renaming
                .iter()
                .any(|(from, to)| from != to && *from == value)
        })
    {
        return Ok(proposition);
    }
    proposition.remapped_value_ids(|value| {
        renaming
            .iter()
            .find(|(from, _)| *from == value)
            .map_or(value, |(_, to)| *to)
    })
}

/// Rename `proposition` only when it actually names a value that `renaming`
/// maps to a different value. Avoids cloning, comparing, and dropping the
/// majority of dominating knowledge rows that do not mention any arrival argument.
pub(super) fn rename_if_changed(
    proposition: &Proposition,
    inputs: &[ValueId],
    renaming: &[(ValueId, ValueId)],
) -> Result<Option<Proposition>, &'static str> {
    let hits = renaming
        .iter()
        .any(|(from, to)| from != to && inputs.binary_search(from).is_ok());
    if !hits {
        return Ok(None);
    }
    let renamed = rename(proposition.clone(), renaming)?;
    Ok((renamed != *proposition).then_some(renamed))
}
