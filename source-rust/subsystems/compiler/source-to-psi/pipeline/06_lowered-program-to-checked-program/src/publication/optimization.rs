//! Run selected passes on the untouched, unsealed input of the first judgment.
//! Only the executable closure is transformed. Its proof tables, the generic
//! forms and every conformance witness go through the ordinary checker again.
use ::optimization::{PsiOptimization, PsiOptimizationSelections};
use arena::{IdSet, IdTable};
use diagnostics::{CheckingRefusalKind, Diagnostic};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerValue, OperationId, QualifiedScalarType,
    ScalarQualificationSetId, ScalarType, ValueId,
};
use std::cmp::Reverse;
use std::collections::{HashMap, VecDeque};
use terminal_check_tables::compilation::TerminalCompilation;
use terminal_check_tables::edges::{Actual, Callee};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::{Justification, ValueOrigin};
use terminal_check_tables::{MachineTables, ProgramPoint};
use terminal_psi::{Block, OperationKind, SuccessorEdge, TerminalMachine, Terminator};

pub(super) fn apply(
    mut program: TerminalCompilation,
    selections: &PsiOptimizationSelections,
) -> Result<TerminalCompilation, Vec<Diagnostic>> {
    let TerminalCompilation::Prepared(prepared) = &mut program else {
        return Err(vec![
            Diagnostic::error(
                "internal compiler error: accepted Psi is missing its compilation unit",
            )
            .with_refusal_kind(CheckingRefusalKind::CheckerDefect),
        ]);
    };
    let closure = prepared.closure.as_mut().map_err(|_| {
        vec![
            Diagnostic::error("compiler defect: accepted Psi has no executable closure")
                .with_refusal_kind(CheckingRefusalKind::CheckerDefect),
        ]
    })?;
    for &pass in selections.as_slice() {
        match pass {
            PsiOptimization::ControlFlowCleanup
            | PsiOptimization::SparseConditionalConstantPropagation
            | PsiOptimization::CopyPropagation
            | PsiOptimization::GlobalValueNumbering
            | PsiOptimization::DeadPureScalarElimination
            | PsiOptimization::ProofCheckElision
            | PsiOptimization::LoopInvariantScalarMotion => {
                let scalar_qualifications = &closure.module.types.scalar_qualifications;
                for machine in &mut closure.module.machines {
                    let tables = closure.tables.machines.get(machine.id).ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "compiler defect: checked machine lost its value table",
                            )
                            .with_refusal_kind(CheckingRefusalKind::CheckerDefect),
                        ]
                    })?;
                    match pass {
                        PsiOptimization::ControlFlowCleanup => {
                            cleanup_control_flow(machine, tables);
                        }
                        PsiOptimization::SparseConditionalConstantPropagation => {
                            propagate_constants(machine, tables);
                        }
                        PsiOptimization::CopyPropagation => {
                            propagate_copies(machine, tables, scalar_qualifications);
                        }
                        PsiOptimization::GlobalValueNumbering => {
                            number_global_values(machine, tables, scalar_qualifications);
                        }
                        PsiOptimization::DeadPureScalarElimination => {
                            eliminate_dead_pure_scalars(machine, tables, scalar_qualifications);
                        }
                        PsiOptimization::ProofCheckElision => {
                            elide_proof_checks(machine, tables, scalar_qualifications);
                        }
                        PsiOptimization::LoopInvariantScalarMotion => {
                            hoist_loop_invariant_scalars(machine, tables, scalar_qualifications);
                        }
                        _ => unreachable!(),
                    }
                }
            }
            other => {
                return Err(vec![
                    Diagnostic::error(format!(
                        "not supported yet: source Psi optimization `{}` has no implemented pass",
                        other.name()
                    ))
                    .with_refusal_kind(CheckingRefusalKind::UnsupportedOptimizationPass),
                ]);
            }
        }
    }
    Ok(program)
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Fact {
    /// No executable predecessor or definition has supplied this value yet.
    #[default]
    Unseen,
    Boolean(bool),
    Integer(IntegerValue),
    Varying,
}

impl Fact {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unseen, value) | (value, Self::Unseen) => value,
            (left, right) if left == right => left,
            _ => Self::Varying,
        }
    }
}

/// Track executable predecessors and constants together. A new predecessor
/// can invalidate an earlier constant. Its readers must run again before
/// any operation is rewritten.
#[derive(Default)]
struct ValueState {
    fact: Fact,
    readers: Vec<BlockId>,
}

#[derive(Default)]
struct Worklist {
    queue: VecDeque<BlockId>,
    queued: IdSet<BlockId>,
}

impl Worklist {
    fn push(&mut self, block: BlockId) {
        if self.queued.insert(block) {
            self.queue.push_back(block);
        }
    }

    fn pop(&mut self) -> Option<BlockId> {
        let block = self.queue.pop_front()?;
        self.queued.remove(block);
        Some(block)
    }
}

struct Propagation<'a> {
    blocks: &'a [Block],
    reached: IdSet<BlockId>,
    pending: Worklist,
    values: IdTable<ValueId, ValueState>,
}

impl<'a> Propagation<'a> {
    fn block(&self, id: BlockId) -> &'a Block {
        // The first judgment checked the dense ordinal order of each block.
        &self.blocks[usize::try_from(id.get() - 1).expect("checked block ordinal")]
    }

    fn read(&mut self, block: BlockId, value: ValueId) -> Fact {
        let state = self.values.get_mut(value).expect("checked scalar use");
        // Keep one reader per block even across repeated visits to a loop.
        if let Err(position) = state.readers.binary_search(&block) {
            state.readers.insert(position, block);
        }
        state.fact
    }

    fn merge(&mut self, value: ValueId, incoming: Fact) {
        let state = self
            .values
            .get_mut(value)
            .expect("checked scalar definition");
        let joined = state.fact.join(incoming);
        if joined != state.fact {
            state.fact = joined;
            for &reader in &state.readers {
                self.pending.push(reader);
            }
        }
    }

    fn reach(&mut self, target: BlockId) {
        if self.reached.insert(target) {
            self.pending.push(target);
        }
    }

    fn arrive(&mut self, from: BlockId, target: BlockId, arguments: Option<&[ValueId]>) {
        self.reach(target);
        let destination = self.block(target);
        for (position, formal) in destination.parameters.iter().enumerate() {
            let incoming = arguments
                .and_then(|args| args.get(position))
                .map(|&argument| self.read(from, argument))
                .unwrap_or(Fact::Varying);
            self.merge(formal.id, incoming);
        }
    }

    fn evaluate(&mut self, block: BlockId, operation: &OperationKind) -> Fact {
        use OperationKind as Op;
        match *operation {
            Op::BooleanConstant { value } => Fact::Boolean(value),
            Op::IntegerConstant { value } => Fact::Integer(value),
            Op::BooleanNot { operand } => match self.read(block, operand) {
                Fact::Boolean(value) => Fact::Boolean(!value),
                Fact::Unseen => Fact::Unseen,
                _ => Fact::Varying,
            },
            Op::BooleanEqual { left, right }
            | Op::IntegerEqual { left, right }
            | Op::IntegerLessThan { left, right }
            | Op::IntegerLessOrEqual { left, right } => {
                let ordering = match (self.read(block, left), self.read(block, right)) {
                    (Fact::Varying, _) | (_, Fact::Varying) => return Fact::Varying,
                    (Fact::Unseen, _) | (_, Fact::Unseen) => return Fact::Unseen,
                    (Fact::Boolean(left), Fact::Boolean(right)) => left.cmp(&right),
                    (
                        Fact::Integer(IntegerValue::Signed(left)),
                        Fact::Integer(IntegerValue::Signed(right)),
                    ) => left.cmp(&right),
                    (
                        Fact::Integer(IntegerValue::Unsigned(left)),
                        Fact::Integer(IntegerValue::Unsigned(right)),
                    ) => left.cmp(&right),
                    _ => return Fact::Varying,
                };
                Fact::Boolean(match operation {
                    Op::IntegerLessThan { .. } => ordering.is_lt(),
                    Op::IntegerLessOrEqual { .. } => ordering.is_le(),
                    _ => ordering.is_eq(),
                })
            }
            _ => Fact::Varying,
        }
    }

    fn visit(&mut self, id: BlockId) {
        let block = self.block(id);
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar() {
                let value = self.evaluate(id, &operation.kind);
                self.merge(result.id, value);
            }
        }
        match &block.terminator {
            Terminator::Jump {
                target, arguments, ..
            } => self.arrive(id, *target, Some(arguments)),
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                let value = self.read(id, *condition);
                for (required, edge) in [(true, when_true), (false, when_false)] {
                    if value == Fact::Varying || value == Fact::Boolean(required) {
                        self.arrive(id, edge.target, Some(&edge.arguments));
                    }
                }
            }
            // Case payloads depend on the tested storage. Every case may run.
            other => {
                for target in other.successor_targets() {
                    self.arrive(id, target, None);
                }
            }
        }
    }
}

fn propagate_constants(
    machine: &mut TerminalMachine,
    tables: &terminal_check_tables::MachineTables,
) {
    if machine.blocks.is_empty() {
        return;
    }
    let values = {
        let mut propagation = Propagation {
            blocks: &machine.blocks,
            values: tables.values.map(|_, _| ValueState::default()),
            reached: IdSet::default(),
            pending: Worklist::default(),
        };
        propagation.reach(machine.entry);
        let entry = propagation.block(machine.entry);
        for value in machine.parameters.iter().chain(&entry.parameters) {
            propagation.merge(value.id, Fact::Varying);
        }
        while let Some(block) = propagation.pending.pop() {
            propagation.visit(block);
        }
        propagation.values
    };
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if let Some(Fact::Boolean(value)) = values.get(result.id).map(|state| state.fact) {
                // Only a pure comparison or negation can infer a new Boolean.
                // Keep operation and result identities so all uses, source
                // correspondences and operation-local check rows retain their site.
                operation.kind = OperationKind::BooleanConstant { value };
            }
        }
    }
}

fn zero_constant(scalar_type: ScalarType) -> Option<OperationKind> {
    match scalar_type {
        ScalarType::Boolean => Some(OperationKind::BooleanConstant { value: false }),
        ScalarType::Integer(integer) => Some(OperationKind::IntegerConstant {
            value: match integer.sign() {
                IntegerSign::Signed => IntegerValue::Signed(0),
                IntegerSign::Unsigned => IntegerValue::Unsigned(0),
            },
        }),
        _ => None,
    }
}

/// Values named by proof tables, contracts, or scalar qualification bindings
/// must retain their exact SSA definition and operands so the second
/// lowered-form check observes the same proof and coercion subjects.
fn protected_values(
    machine: &TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) -> IdSet<ValueId> {
    let mut protected = IdSet::default();
    for (_, row) in tables.knowledge.iter() {
        if let Some(proposition) = tables.propositions.get(row.proposition) {
            proposition.visit_value_ids(|id| {
                protected.insert(id);
            });
        }
    }
    for (_, row) in tables.obligations.iter() {
        match row.kind {
            ObligationKind::IntegerWidthPositive { parameter } => {
                protected.insert(parameter);
            }
            ObligationKind::RecordIndexCompatibility { index } => {
                if let Some(proposition) = tables.record_index_equalities.get(index as usize) {
                    proposition.visit_value_ids(|id| {
                        protected.insert(id);
                    });
                }
            }
            _ => {}
        }
    }
    for clause in &machine.contract.requires {
        clause.visit_value_ids(|id| {
            protected.insert(id);
        });
    }
    for clause in &machine.contract.ensures {
        clause.proposition.visit_value_ids(|id| {
            protected.insert(id);
        });
    }
    for term in &tables.erased_field_terms {
        term.term.visit_value_ids(|id| {
            protected.insert(id);
            true
        });
    }
    for (_, invocation) in tables.invocations.iter() {
        if let Callee::Selected { callable } = invocation.callee {
            protected.insert(callable);
        }
        for actual in &invocation.actuals {
            if let Actual::Value(id) = *actual {
                protected.insert(id);
            }
        }
    }
    for (_, contract) in tables.collection_contracts.iter() {
        if let Some(length) = contract.collection_length {
            protected.insert(length);
        }
        if let Some(extent) = &contract.extent {
            extent.visit_value_ids(|id| {
                protected.insert(id);
                true
            });
        }
        for &actual in &contract.scalar_actuals {
            protected.insert(actual);
        }
        for clause in &contract.requires {
            clause.visit_value_ids(|id| {
                protected.insert(id);
            });
        }
        for clause in &contract.ensures {
            clause.visit_value_ids(|id| {
                protected.insert(id);
            });
        }
    }
    for coercion in &scalar_qualifications.coercions {
        if coercion.machine == machine.id {
            protected.insert(coercion.source);
            protected.insert(coercion.destination);
        }
    }
    for returned in &scalar_qualifications.returns {
        if returned.machine == machine.id {
            protected.insert(returned.source);
            protected.insert(returned.result);
        }
    }
    if let Some(terminal_psi::TerminalRankedScc::Natural(cycles)) = &machine.ranked_scc {
        for cycle in cycles {
            for (_, observation) in cycle.observations.iter() {
                protected.insert(observation.value);
            }
        }
    }
    protected
}

fn obligation_edges(machine: &TerminalMachine, tables: &MachineTables) -> IdSet<EdgeId> {
    let mut edges = IdSet::default();
    for (_, row) in tables.obligations.iter() {
        if let ProgramPoint::Edge(edge) = row.created_at {
            edges.insert(edge);
        }
        if let ObligationKind::TheoremRequirement { edge, .. }
        | ObligationKind::RankComparison { edge, .. } = row.kind
        {
            edges.insert(edge);
        }
    }
    if let Some(terminal_psi::TerminalRankedScc::Natural(cycles)) = &machine.ranked_scc {
        for cycle in cycles {
            for edge in &cycle.edges {
                edges.insert(edge.edge);
            }
        }
    }
    edges
}

fn same_successor_effect(left: &SuccessorEdge, right: &SuccessorEdge) -> bool {
    left.target == right.target
        && left.arguments == right.arguments
        && left.erased_arguments == right.erased_arguments
        && left.erased_proof_arguments == right.erased_proof_arguments
        && left.structural_arguments == right.structural_arguments
        && left.cleanup_actions == right.cleanup_actions
}

fn jump_from_successor(successor: SuccessorEdge) -> Terminator {
    Terminator::Jump {
        edge: successor.edge,
        target: successor.target,
        arguments: successor.arguments,
        erased_arguments: successor.erased_arguments,
        erased_proof_arguments: successor.erased_proof_arguments,
        structural_arguments: successor.structural_arguments,
        cleanup_actions: successor.cleanup_actions,
    }
}

fn block_index(id: BlockId) -> usize {
    usize::try_from(id.get() - 1).expect("checked block ordinal")
}

/// Fold conditional branches whose condition is a known Boolean constant or
/// whose two arms perform the exact same transfer, provided the dropped edge
/// owns no obligation row and its target remains reachable through another edge.
fn cleanup_control_flow(machine: &mut TerminalMachine, tables: &MachineTables) {
    let mut boolean_constants: IdTable<ValueId, Option<bool>> = tables.values.map(|_, _| None);
    let mut incoming_count = vec![0usize; machine.blocks.len()];
    if !machine.blocks.is_empty() {
        incoming_count[block_index(machine.entry)] += 1;
    }
    for block in &machine.blocks {
        for operation in &block.operations {
            if let (Some(result), OperationKind::BooleanConstant { value }) =
                (operation.result.scalar(), &operation.kind)
                && let Some(slot) = boolean_constants.get_mut(result.id)
            {
                *slot = Some(*value);
            }
        }
        for target in block.terminator.successor_targets() {
            incoming_count[block_index(target)] += 1;
        }
    }
    let owed_edges = obligation_edges(machine, tables);
    for block in &mut machine.blocks {
        let take_true = match &block.terminator {
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                if let Some(Some(value)) = boolean_constants.get(*condition).copied() {
                    Some(value)
                } else if same_successor_effect(when_true, when_false) {
                    Some(true)
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(take_true) = take_true else {
            continue;
        };
        let (dead_edge, dead_target) = match &block.terminator {
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                if take_true {
                    (when_false.edge, when_false.target)
                } else {
                    (when_true.edge, when_true.target)
                }
            }
            _ => unreachable!(),
        };
        if owed_edges.contains(dead_edge) {
            continue;
        }
        let target_slot = block_index(dead_target);
        if incoming_count[target_slot] <= 1 {
            continue;
        }
        incoming_count[target_slot] -= 1;
        let Terminator::Conditional {
            when_true,
            when_false,
            ..
        } = std::mem::replace(
            &mut block.terminator,
            Terminator::ReturnUnit {
                edge: dead_edge,
                cleanup_actions: Vec::new(),
            },
        )
        else {
            unreachable!()
        };
        block.terminator = jump_from_successor(if take_true { when_true } else { when_false });
    }
}

fn resolve_alias(mut value: ValueId, aliases: &IdTable<ValueId, Option<ValueId>>) -> ValueId {
    while let Some(Some(next)) = aliases.get(value).copied() {
        if next == value {
            break;
        }
        value = next;
    }
    value
}

fn apply_substitutions(
    machine: &mut TerminalMachine,
    aliases: &IdTable<ValueId, Option<ValueId>>,
    has_aliases: bool,
) {
    if !has_aliases {
        return;
    }
    let mut substitute = |id: ValueId| resolve_alias(id, aliases);
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            operation.kind.map_scalar_uses(&mut substitute);
        }
        block.terminator.map_scalar_uses(&mut substitute);
    }
}

/// Forward trivial same-type scalar copies (identity representation views with
/// no landing obligation, and block parameters whose every arrival supplies the
/// same dominating machine parameter).
fn propagate_copies(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let protected = protected_values(machine, tables, scalar_qualifications);
    let mut value_types: IdTable<ValueId, Option<QualifiedScalarType>> =
        tables.values.map(|_, _| None);
    let mut machine_parameters = IdSet::default();
    for parameter in &machine.parameters {
        machine_parameters.insert(parameter.id);
        if let Some(slot) = value_types.get_mut(parameter.id) {
            *slot = Some(parameter.value_type());
        }
    }
    for block in &machine.blocks {
        for parameter in &block.parameters {
            if let Some(slot) = value_types.get_mut(parameter.id) {
                *slot = Some(parameter.value_type());
            }
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar()
                && let Some(slot) = value_types.get_mut(result.id)
            {
                *slot = Some(result.value_type());
            }
        }
    }

    let mut aliases: IdTable<ValueId, Option<ValueId>> = tables.values.map(|_, _| None);
    let mut has_aliases = false;
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if protected.contains(result.id) {
                continue;
            }
            if let OperationKind::ScalarRepresentationView {
                operand,
                landing_obligation: None,
            } = operation.kind
                && value_types.get(operand).copied().flatten() == Some(result.value_type())
                && operand != result.id
                && let Some(slot) = aliases.get_mut(result.id)
            {
                *slot = Some(operand);
                has_aliases = true;
            }
        }
    }

    let mut incoming: Vec<Vec<Vec<ValueId>>> = vec![Vec::new(); machine.blocks.len()];
    for block in &machine.blocks {
        for target in block.terminator.successor_targets() {
            for args in block.terminator.scalar_arguments_to(target) {
                incoming[block_index(target)].push(args.to_vec());
            }
        }
    }
    for block in &machine.blocks {
        if block.id == machine.entry || block.parameters.is_empty() {
            continue;
        }
        let arrivals = &incoming[block_index(block.id)];
        if arrivals.is_empty() {
            continue;
        }
        for (position, formal) in block.parameters.iter().enumerate() {
            if protected.contains(formal.id) {
                continue;
            }
            let mut common = None;
            let mut uniform = true;
            for args in arrivals {
                let Some(&arg) = args.get(position) else {
                    uniform = false;
                    break;
                };
                match common {
                    None => common = Some(arg),
                    Some(prev) if prev == arg => {}
                    Some(_) => {
                        uniform = false;
                        break;
                    }
                }
            }
            if uniform
                && let Some(source) = common
                && machine_parameters.contains(source)
                && value_types.get(source).copied().flatten() == Some(formal.value_type())
                && let Some(slot) = aliases.get_mut(formal.id)
            {
                *slot = Some(source);
                has_aliases = true;
            }
        }
    }

    apply_substitutions(machine, &aliases, has_aliases);
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum PureExprKey {
    BooleanConstant(bool),
    IntegerConstant(IntegerValue),
    BooleanNot(ValueId),
    BooleanEqual(ValueId, ValueId),
    IntegerEqual(ValueId, ValueId),
    IntegerLessThan(ValueId, ValueId),
    IntegerLessOrEqual(ValueId, ValueId),
    IntegerBitwiseNot(ValueId),
    IntegerBitwiseAnd(ValueId, ValueId),
    IntegerBitwiseOr(ValueId, ValueId),
    IntegerBitwiseXor(ValueId, ValueId),
    WrappingIntegerAdd(ValueId, ValueId),
    WrappingIntegerSubtract(ValueId, ValueId),
    WrappingIntegerMultiply(ValueId, ValueId),
    WrappingIntegerShiftLeft(ValueId, ValueId),
    WrappingIntegerShiftRight(ValueId, ValueId),
    SaturatingIntegerAdd(ValueId, ValueId),
    SaturatingIntegerSubtract(ValueId, ValueId),
    SaturatingIntegerMultiply(ValueId, ValueId),
}

fn ordered_pair(left: ValueId, right: ValueId) -> (ValueId, ValueId) {
    if left <= right {
        (left, right)
    } else {
        (right, left)
    }
}

fn pure_expr_key(kind: &OperationKind) -> Option<PureExprKey> {
    use OperationKind as Op;
    Some(match *kind {
        Op::BooleanConstant { value } => PureExprKey::BooleanConstant(value),
        Op::IntegerConstant { value } => PureExprKey::IntegerConstant(value),
        Op::BooleanNot { operand } => PureExprKey::BooleanNot(operand),
        Op::BooleanEqual { left, right } => {
            let (a, b) = ordered_pair(left, right);
            PureExprKey::BooleanEqual(a, b)
        }
        Op::IntegerEqual { left, right } => {
            let (a, b) = ordered_pair(left, right);
            PureExprKey::IntegerEqual(a, b)
        }
        Op::IntegerLessThan { left, right } => PureExprKey::IntegerLessThan(left, right),
        Op::IntegerLessOrEqual { left, right } => PureExprKey::IntegerLessOrEqual(left, right),
        Op::IntegerBitwiseNot { operand } => PureExprKey::IntegerBitwiseNot(operand),
        Op::IntegerBitwiseAnd { left, right } => {
            let (a, b) = ordered_pair(left, right);
            PureExprKey::IntegerBitwiseAnd(a, b)
        }
        Op::IntegerBitwiseOr { left, right } => {
            let (a, b) = ordered_pair(left, right);
            PureExprKey::IntegerBitwiseOr(a, b)
        }
        Op::IntegerBitwiseXor { left, right } => {
            let (a, b) = ordered_pair(left, right);
            PureExprKey::IntegerBitwiseXor(a, b)
        }
        Op::WrappingIntegerAdd { left, right } => {
            let (a, b) = ordered_pair(left, right);
            PureExprKey::WrappingIntegerAdd(a, b)
        }
        Op::WrappingIntegerSubtract { left, right } => {
            PureExprKey::WrappingIntegerSubtract(left, right)
        }
        Op::WrappingIntegerMultiply { left, right } => {
            let (a, b) = ordered_pair(left, right);
            PureExprKey::WrappingIntegerMultiply(a, b)
        }
        Op::WrappingIntegerShiftLeft { value, count } => {
            PureExprKey::WrappingIntegerShiftLeft(value, count)
        }
        Op::WrappingIntegerShiftRight { value, count } => {
            PureExprKey::WrappingIntegerShiftRight(value, count)
        }
        Op::SaturatingIntegerAdd { left, right } => {
            let (a, b) = ordered_pair(left, right);
            PureExprKey::SaturatingIntegerAdd(a, b)
        }
        Op::SaturatingIntegerSubtract { left, right } => {
            PureExprKey::SaturatingIntegerSubtract(left, right)
        }
        Op::SaturatingIntegerMultiply { left, right } => {
            let (a, b) = ordered_pair(left, right);
            PureExprKey::SaturatingIntegerMultiply(a, b)
        }
        _ => return None,
    })
}

/// Deduplicate identical pure, obligation-free scalar expressions within each
/// basic block by forwarding uses of later duplicates to the earlier value.
fn number_global_values(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let protected = protected_values(machine, tables, scalar_qualifications);
    let mut aliases: IdTable<ValueId, Option<ValueId>> = tables.values.map(|_, _| None);
    let mut has_aliases = false;
    for block in &machine.blocks {
        let mut seen: HashMap<(PureExprKey, QualifiedScalarType), ValueId> = HashMap::new();
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO
                || protected.contains(result.id)
            {
                continue;
            }
            let Some(key) = pure_expr_key(&operation.kind) else {
                continue;
            };
            let entry = (key, result.value_type());
            if let Some(&earlier) = seen.get(&entry) {
                if let Some(slot) = aliases.get_mut(result.id) {
                    *slot = Some(earlier);
                    has_aliases = true;
                }
            } else {
                seen.insert(entry, result.id);
            }
        }
    }
    apply_substitutions(machine, &aliases, has_aliases);
}

fn is_dead_eliminable_pure_scalar(kind: &OperationKind) -> bool {
    pure_expr_key(kind).is_some()
        && !matches!(
            kind,
            OperationKind::BooleanConstant { .. } | OperationKind::IntegerConstant { .. }
        )
}

/// Replace unused pure, obligation-free, non-constant scalar operations with a
/// trivial constant of the same scalar type (iterated to fixed point). Keeping
/// the operation and its `ValueId` preserves `tables.values` and source sites.
fn eliminate_dead_pure_scalars(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let protected = protected_values(machine, tables, scalar_qualifications);
    loop {
        let mut used = protected.clone();
        for block in &mut machine.blocks {
            for operation in &mut block.operations {
                operation.kind.map_scalar_uses(&mut |id| {
                    used.insert(id);
                    id
                });
            }
            block.terminator.map_scalar_uses(&mut |id| {
                used.insert(id);
                id
            });
        }
        let mut changed = false;
        for block in &mut machine.blocks {
            for operation in &mut block.operations {
                let Some(result) = operation.result.scalar() else {
                    continue;
                };
                if result.qualifications != ScalarQualificationSetId::ZERO
                    || used.contains(result.id)
                    || !is_dead_eliminable_pure_scalar(&operation.kind)
                {
                    continue;
                }
                if let Some(replacement) = zero_constant(result.scalar_type) {
                    operation.kind = replacement;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
}

/// Simplify tautological self-comparisons and self-cancellations on pure,
/// obligation-free scalar operations while keeping their value identities intact.
fn elide_proof_checks(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let protected = protected_values(machine, tables, scalar_qualifications);
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO
                || protected.contains(result.id)
            {
                continue;
            }
            let replacement = match operation.kind {
                OperationKind::BooleanEqual { left, right }
                | OperationKind::IntegerEqual { left, right }
                | OperationKind::IntegerLessOrEqual { left, right }
                    if left == right =>
                {
                    Some(OperationKind::BooleanConstant { value: true })
                }
                OperationKind::IntegerLessThan { left, right } if left == right => {
                    Some(OperationKind::BooleanConstant { value: false })
                }
                OperationKind::WrappingIntegerSubtract { left, right }
                | OperationKind::IntegerBitwiseXor { left, right }
                    if left == right =>
                {
                    zero_constant(result.scalar_type)
                }
                _ => None,
            };
            if let Some(replacement) = replacement {
                operation.kind = replacement;
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScalarDefSite {
    MachineEntry,
    Block(BlockId),
}

struct NaturalLoop {
    header: BlockId,
    preheader: BlockId,
    header_depth: usize,
    blocks: IdSet<BlockId>,
}

fn hoistable_pure_scalar_operands(kind: &OperationKind) -> Option<(bool, [Option<ValueId>; 2])> {
    use OperationKind as Op;
    Some(match *kind {
        Op::BooleanConstant { .. } | Op::IntegerConstant { .. } => (true, [None, None]),
        Op::BooleanNot { operand }
        | Op::IntegerBitwiseNot { operand }
        | Op::IntegerWiden { operand }
        | Op::ScalarRepresentationView {
            operand,
            landing_obligation: None,
        } => (false, [Some(operand), None]),
        Op::BooleanEqual { left, right }
        | Op::IntegerEqual { left, right }
        | Op::IntegerLessThan { left, right }
        | Op::IntegerLessOrEqual { left, right }
        | Op::IntegerBitwiseAnd { left, right }
        | Op::IntegerBitwiseOr { left, right }
        | Op::IntegerBitwiseXor { left, right }
        | Op::WrappingIntegerAdd { left, right }
        | Op::WrappingIntegerSubtract { left, right }
        | Op::WrappingIntegerMultiply { left, right }
        | Op::SaturatingIntegerAdd { left, right }
        | Op::SaturatingIntegerSubtract { left, right }
        | Op::SaturatingIntegerMultiply { left, right } => (false, [Some(left), Some(right)]),
        Op::WrappingIntegerShiftLeft { value, count }
        | Op::WrappingIntegerShiftRight { value, count } => (false, [Some(value), Some(count)]),
        _ => return None,
    })
}

struct HoistProtections {
    /// Operations that cannot be moved at all (obligations, storage boundaries,
    /// or knowledge rows with loop-local premises).
    pinned_ops: IdSet<OperationId>,
    /// Operations whose `OperationSemantics` is recorded in `tables.knowledge`.
    /// Moving them intact (without rewriting operands) preserves dominance;
    /// rewriting an operand via a loop-parameter alias would mismatch the fact.
    semantics_ops: IdSet<OperationId>,
}

fn hoist_protections(tables: &MachineTables) -> HoistProtections {
    let mut pinned_ops = IdSet::default();
    let mut semantics_ops = IdSet::default();
    for (_, row) in tables.obligations.iter() {
        if let ProgramPoint::AfterOperation(operation) = row.created_at {
            pinned_ops.insert(operation);
        }
    }
    for (_, row) in tables.knowledge.iter() {
        let is_unconditional_op_semantics = matches!(
            (row.available_from, row.justification),
            (
                ProgramPoint::AfterOperation(available),
                Justification::OperationSemantics(justified),
            ) if available == justified && row.premises.is_empty()
        );
        if is_unconditional_op_semantics {
            if let Justification::OperationSemantics(operation) = row.justification {
                semantics_ops.insert(operation);
            }
        } else {
            if let ProgramPoint::AfterOperation(operation) = row.available_from {
                pinned_ops.insert(operation);
            }
            if let Justification::OperationSemantics(operation) = row.justification {
                pinned_ops.insert(operation);
            }
        }
    }
    for (_, row) in tables.values.iter() {
        match row.origin {
            ValueOrigin::StorageContent {
                after: Some(operation),
                ..
            }
            | ValueOrigin::StorageCase {
                after: Some(operation),
                ..
            } => {
                pinned_ops.insert(operation);
            }
            _ => {}
        }
    }
    HoistProtections {
        pinned_ops,
        semantics_ops,
    }
}

fn natural_loops(machine: &TerminalMachine, graph: &crate::Graph) -> Vec<NaturalLoop> {
    let mut back_edges_by_header: Vec<Vec<BlockId>> = vec![Vec::new(); machine.blocks.len()];
    for block in &machine.blocks {
        let Ok(latch_dom) = graph.dominance_of(block.id) else {
            continue;
        };
        for target in block.terminator.successor_targets() {
            if let Ok(header_dom) = graph.dominance_of(target)
                && header_dom.dominates(latch_dom)
            {
                back_edges_by_header[block_index(target)].push(block.id);
            }
        }
    }

    let mut loops = Vec::new();
    for (header_slot, latches) in back_edges_by_header.into_iter().enumerate() {
        if latches.is_empty() {
            continue;
        }
        let header = machine.blocks[header_slot].id;
        if header == machine.entry {
            continue;
        }
        let Ok(header_dom) = graph.dominance_of(header) else {
            continue;
        };
        let mut blocks = IdSet::default();
        blocks.insert(header);
        let mut worklist = Vec::new();
        for latch in latches {
            if blocks.insert(latch) {
                worklist.push(latch);
            }
        }
        while let Some(current) = worklist.pop() {
            let Ok(preds) = graph.predecessors(current) else {
                continue;
            };
            for &pred in preds {
                if blocks.insert(pred) {
                    worklist.push(pred);
                }
            }
        }
        let reducible = machine.blocks.iter().all(|block| {
            !blocks.contains(block.id)
                || graph
                    .dominance_of(block.id)
                    .is_ok_and(|dom| header_dom.dominates(dom))
        });
        if !reducible {
            continue;
        }
        let Ok(header_preds) = graph.predecessors(header) else {
            continue;
        };
        let mut outside_preheader: Option<BlockId> = None;
        let mut unique_preheader = true;
        for &pred in header_preds {
            if blocks.contains(pred) {
                continue;
            }
            match outside_preheader {
                None => outside_preheader = Some(pred),
                Some(existing) if existing == pred => {}
                Some(_) => {
                    unique_preheader = false;
                    break;
                }
            }
        }
        let Some(preheader) = outside_preheader.filter(|_| unique_preheader) else {
            continue;
        };
        if !graph
            .dominance_of(preheader)
            .is_ok_and(|pred_dom| pred_dom.dominates(header_dom))
        {
            continue;
        }
        loops.push(NaturalLoop {
            header,
            preheader,
            header_depth: header_dom.depth(),
            blocks,
        });
    }

    loops.sort_by_key(|natural_loop| (Reverse(natural_loop.header_depth), natural_loop.header));
    loops
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ParamSource {
    Unseen,
    Outside(ValueId),
    Varying,
}

impl ParamSource {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unseen, value) | (value, Self::Unseen) => value,
            (Self::Outside(left), Self::Outside(right)) if left == right => Self::Outside(left),
            _ => Self::Varying,
        }
    }
}

/// Resolve loop-local block parameters that always carry the same outside
/// dominating value on every arrival into and within `natural_loop`.
fn loop_invariant_block_parameters(
    machine: &TerminalMachine,
    tables: &MachineTables,
    graph: &crate::Graph,
    natural_loop: &NaturalLoop,
    incoming_args: &[Vec<Vec<ValueId>>],
    outside_invariant: &IdSet<ValueId>,
    value_types: &IdTable<ValueId, Option<QualifiedScalarType>>,
) -> (IdTable<ValueId, Option<ValueId>>, bool) {
    let mut param_sources: IdTable<ValueId, Option<ParamSource>> = tables.values.map(|_, _| None);
    let mut loop_param_blocks = Vec::new();
    let mut has_params = false;
    for block in &machine.blocks {
        if !natural_loop.blocks.contains(block.id) || block.parameters.is_empty() {
            continue;
        }
        loop_param_blocks.push(block.id);
        for formal in &block.parameters {
            if let Some(slot) = param_sources.get_mut(formal.id) {
                *slot = Some(ParamSource::Unseen);
                has_params = true;
            }
        }
    }
    let mut resolved: IdTable<ValueId, Option<ValueId>> = tables.values.map(|_, _| None);
    if !has_params {
        return (resolved, false);
    }

    loop {
        let mut changed = false;
        for &block_id in &loop_param_blocks {
            let block = &machine.blocks[block_index(block_id)];
            let arrivals = &incoming_args[block_index(block_id)];
            let expected_preds = graph.predecessors(block_id).map(|p| p.len()).unwrap_or(0);
            let complete_arrivals = !arrivals.is_empty() && arrivals.len() == expected_preds;
            for (position, formal) in block.parameters.iter().enumerate() {
                let current = param_sources
                    .get(formal.id)
                    .copied()
                    .flatten()
                    .unwrap_or(ParamSource::Varying);
                if current == ParamSource::Varying {
                    continue;
                }
                let next = if !complete_arrivals {
                    ParamSource::Varying
                } else {
                    let mut joined = ParamSource::Unseen;
                    for args in arrivals {
                        let Some(&arg) = args.get(position) else {
                            joined = ParamSource::Varying;
                            break;
                        };
                        let incoming = if arg == formal.id {
                            ParamSource::Unseen
                        } else if outside_invariant.contains(arg) {
                            ParamSource::Outside(arg)
                        } else if let Some(source) = param_sources.get(arg).copied().flatten() {
                            source
                        } else {
                            ParamSource::Varying
                        };
                        joined = joined.join(incoming);
                        if joined == ParamSource::Varying {
                            break;
                        }
                    }
                    joined
                };
                if next != current
                    && let Some(slot) = param_sources.get_mut(formal.id)
                {
                    *slot = Some(next);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut has_resolved = false;
    for &block_id in &loop_param_blocks {
        let block = &machine.blocks[block_index(block_id)];
        for formal in &block.parameters {
            if let Some(ParamSource::Outside(source)) =
                param_sources.get(formal.id).copied().flatten()
                && value_types.get(source).copied().flatten() == Some(formal.value_type())
                && let Some(slot) = resolved.get_mut(formal.id)
            {
                *slot = Some(source);
                has_resolved = true;
            }
        }
    }
    (resolved, has_resolved)
}

/// Hoist pure, non-trapping, obligation-free loop-invariant scalar operations
/// out of natural loops into their unique dominating preheader. Bare constants
/// stay in place unless needed by a hoisted computation.
fn hoist_loop_invariant_scalars(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    if machine.blocks.len() < 2 {
        return;
    }
    let Ok(graph) = crate::Graph::new(machine.id, machine, tables) else {
        return;
    };
    let loops = natural_loops(machine, &graph);
    if loops.is_empty() {
        return;
    }
    let Ok(rpo) = graph.reverse_postorder() else {
        return;
    };
    let protected_vals = protected_values(machine, tables, scalar_qualifications);
    let protections = hoist_protections(tables);

    let mut value_defs: IdTable<ValueId, Option<ScalarDefSite>> = tables.values.map(|_, _| None);
    let mut value_types: IdTable<ValueId, Option<QualifiedScalarType>> =
        tables.values.map(|_, _| None);
    for parameter in &machine.parameters {
        if let Some(slot) = value_defs.get_mut(parameter.id) {
            *slot = Some(ScalarDefSite::MachineEntry);
        }
        if let Some(slot) = value_types.get_mut(parameter.id) {
            *slot = Some(parameter.value_type());
        }
    }
    for block in &machine.blocks {
        for parameter in &block.parameters {
            if let Some(slot) = value_defs.get_mut(parameter.id) {
                *slot = Some(ScalarDefSite::Block(block.id));
            }
            if let Some(slot) = value_types.get_mut(parameter.id) {
                *slot = Some(parameter.value_type());
            }
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar() {
                if let Some(slot) = value_defs.get_mut(result.id) {
                    *slot = Some(ScalarDefSite::Block(block.id));
                }
                if let Some(slot) = value_types.get_mut(result.id) {
                    *slot = Some(result.value_type());
                }
            }
        }
    }

    let mut incoming_args: Vec<Vec<Vec<ValueId>>> = vec![Vec::new(); machine.blocks.len()];
    for block in &machine.blocks {
        let mut seen_targets = IdSet::default();
        for target in block.terminator.successor_targets() {
            if !seen_targets.insert(target) {
                continue;
            }
            for args in block.terminator.scalar_arguments_to(target) {
                incoming_args[block_index(target)].push(args.to_vec());
            }
        }
    }

    for natural_loop in loops {
        let preheader = natural_loop.preheader;
        let Ok(preheader_dom) = graph.dominance_of(preheader) else {
            continue;
        };
        let mut outside_invariant = IdSet::default();
        for (value_id, def_site) in value_defs.iter() {
            let dominates_preheader = match *def_site {
                Some(ScalarDefSite::MachineEntry) => true,
                Some(ScalarDefSite::Block(def_block)) => {
                    !natural_loop.blocks.contains(def_block)
                        && graph
                            .dominance_of(def_block)
                            .is_ok_and(|dom| dom.dominates(preheader_dom))
                }
                None => false,
            };
            if dominates_preheader {
                outside_invariant.insert(value_id);
            }
        }

        let (param_aliases, has_param_aliases) = loop_invariant_block_parameters(
            machine,
            tables,
            &graph,
            &natural_loop,
            &incoming_args,
            &outside_invariant,
            &value_types,
        );
        let mut invariant_values = outside_invariant;
        if has_param_aliases {
            for (formal, alias) in param_aliases.iter() {
                if alias.is_some() {
                    invariant_values.insert(formal);
                }
            }
        }

        let loop_rpo: Vec<BlockId> = rpo
            .iter()
            .copied()
            .filter(|&block_id| natural_loop.blocks.contains(block_id))
            .collect();
        let mut invariant_ops = IdSet::default();
        let mut candidates: Vec<(BlockId, OperationId, ValueId, bool, [Option<ValueId>; 2])> =
            Vec::new();
        loop {
            let mut changed = false;
            for &block_id in &loop_rpo {
                let block = &machine.blocks[block_index(block_id)];
                for operation in &block.operations {
                    if invariant_ops.contains(operation.id)
                        || protections.pinned_ops.contains(operation.id)
                        || operation.static_reach_binding.is_some()
                        || operation.required_contract.is_some()
                        || operation.suspension_crossing.is_some()
                    {
                        continue;
                    }
                    let Some(result) = operation.result.scalar() else {
                        continue;
                    };
                    let Some((is_constant, operands)) =
                        hoistable_pure_scalar_operands(&operation.kind)
                    else {
                        continue;
                    };
                    let rewrites_operand = has_param_aliases
                        && operands
                            .into_iter()
                            .flatten()
                            .any(|operand| param_aliases.get(operand).copied().flatten().is_some());
                    let is_comparison_or_boolean = matches!(
                        operation.kind,
                        OperationKind::BooleanNot { .. }
                            | OperationKind::BooleanEqual { .. }
                            | OperationKind::IntegerEqual { .. }
                            | OperationKind::IntegerLessThan { .. }
                            | OperationKind::IntegerLessOrEqual { .. }
                    );
                    if rewrites_operand
                        && (is_comparison_or_boolean
                            || protected_vals.contains(result.id)
                            || protections.semantics_ops.contains(operation.id))
                    {
                        continue;
                    }
                    if operands
                        .into_iter()
                        .flatten()
                        .all(|operand| invariant_values.contains(operand))
                    {
                        invariant_ops.insert(operation.id);
                        invariant_values.insert(result.id);
                        candidates.push((block_id, operation.id, result.id, is_constant, operands));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let mut needed_constants = IdSet::default();
        let mut hoist_ids = IdSet::default();
        let mut hoist_order = Vec::new();
        for &(block_id, op_id, result_id, is_constant, operands) in candidates.iter().rev() {
            if !is_constant || needed_constants.contains(result_id) {
                hoist_ids.insert(op_id);
                hoist_order.push((block_id, op_id, result_id));
                for operand in operands.into_iter().flatten() {
                    needed_constants.insert(operand);
                }
            }
        }
        if hoist_order.is_empty() {
            continue;
        }
        hoist_order.reverse();

        let mut extracted: Vec<Option<terminal_psi::Operation>> =
            vec![None; graph.operation_count()];
        for &block_id in &loop_rpo {
            let block = &mut machine.blocks[block_index(block_id)];
            let mut kept = Vec::with_capacity(block.operations.len());
            for operation in std::mem::take(&mut block.operations) {
                if hoist_ids.contains(operation.id) {
                    let slot =
                        usize::try_from(operation.id.get() - 1).expect("checked operation ordinal");
                    extracted[slot] = Some(operation);
                } else {
                    kept.push(operation);
                }
            }
            block.operations = kept;
        }

        let preheader_block = &mut machine.blocks[block_index(preheader)];
        for (_, op_id, result_id) in hoist_order {
            let slot = usize::try_from(op_id.get() - 1).expect("checked operation ordinal");
            if let Some(mut operation) = extracted[slot].take() {
                if has_param_aliases {
                    operation.kind.map_scalar_uses(&mut |id| {
                        param_aliases.get(id).copied().flatten().unwrap_or(id)
                    });
                }
                preheader_block.operations.push(operation);
                if let Some(slot) = value_defs.get_mut(result_id) {
                    *slot = Some(ScalarDefSite::Block(preheader));
                }
            }
        }
    }
}
