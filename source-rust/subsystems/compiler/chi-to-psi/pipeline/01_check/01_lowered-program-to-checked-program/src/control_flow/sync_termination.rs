// Independently verifies synchronization-proved termination cycles for sealed
// `omega::core` primitives (`wiki/spec/language/concurrency.md#synchronization-proved-termination`).
//
// Only authentic `concurrency/synchronization.omg` machines (committed by
// `core_revision::SYNCHRONIZATION`) may carry `TerminalRankedScc::SynchronizationRetry`.
// Every closed walk in each cyclic SCC must traverse at least one verified
// `ParkedWait` (parking via `AtomicParking::wait(word, expected)` with
// `AtomicParking::acquisition_progress()` on an observed value of `word`) or
// `CompareExchangeContention` (`AtomicCompareExchangeOutcome::Mismatched`
// branch on that same guarded atomic state word). Unguarded busy-spins,
// wrong-branch retries, mismatched words, and non-core callers fail closed.

use crate::control_flow::csr_scc::CsrGraph;
use crate::refusal;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, EdgeId, MachineId, PlaceId, StructuralCaseId, ValueId,
};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{
    AtomicAccessEvent, Block, OperationKind, StructuralTypeShape, TerminalMachine, TerminalModule,
    TerminalSynchronizationRetryCycle, TerminalSynchronizationRetryKind, Terminator,
};

fn violation(machine: MachineId, construct: Construct, detail: &str) -> Refusal {
    refusal(RefusalReason::Violation, machine, construct, detail)
}

fn core_sync_owner_atom() -> &'static str {
    use application_identity::type_identity::{encoding::byte_atom, vocabulary::OwnerForm};
    static OWNER: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
        byte_atom(
            OwnerForm::ToolchainSource,
            &language_core::bundled_files::core_revision::SYNCHRONIZATION,
        )
    });
    OWNER.as_str()
}

/// Returns true only when `machine`'s checked nominal declaration commits to
/// the exact bundled `concurrency/synchronization.omg` revision.
pub(crate) fn is_authentic_core_sync_machine(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> bool {
    let Some(declaration) = &machine.declaration else {
        return false;
    };
    let Some(identity) = module.identities.text(declaration.machine.identity()) else {
        return false;
    };
    let expected_owner = core_sync_owner_atom();
    // Nominal identity encodes `nominal(<owner>, path("concurrency/synchronization.omg::<name>"))`.
    identity.contains(expected_owner) && identity.contains("concurrency/synchronization.omg::")
}

fn is_atomic_parking_boundary(
    module: &TerminalModule,
    boundary_id: BoundaryMachineId,
    method: &str,
) -> bool {
    let Some(boundary) = module.boundary_machine(boundary_id) else {
        return false;
    };
    let Some(declaration) = &boundary.declaration else {
        return false;
    };
    let semantic = module
        .identities
        .text(declaration.source.semantic_declaration)
        .unwrap_or("");
    let callable = module
        .identities
        .text(declaration.source.callable)
        .unwrap_or("");
    let suffix = format!("::{method}");
    semantic.contains("AtomicParking") && (callable == method || callable.ends_with(&suffix))
}

fn block_of(machine: &TerminalMachine, id: BlockId) -> Option<&Block> {
    machine.block(&id)
}

fn place_index(id: PlaceId) -> usize {
    usize::try_from(id.get()).unwrap_or(0)
}

fn value_index(id: ValueId) -> usize {
    usize::try_from(id.get()).unwrap_or(0)
}

/// Computes a dense canonical-root table for `PlaceId`s across whole-place moves,
/// borrows, stores, and block-parameter forwarding inside `machine`.
fn canonical_place_roots(machine: &TerminalMachine) -> Vec<PlaceId> {
    let mut max_place = 0usize;
    for declaration in &machine.structural_parameters {
        max_place = max_place.max(place_index(declaration.place));
    }
    for declaration in &machine.structural_places {
        max_place = max_place.max(place_index(declaration.id));
    }
    for block in &machine.blocks {
        for param in &block.structural_parameters {
            max_place = max_place.max(place_index(param.place));
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.as_structural() {
                max_place = max_place.max(place_index(result.place));
            }
        }
    }
    let mut parent: Vec<PlaceId> = (0..=max_place)
        .map(|index| PlaceId::new(index.max(1) as u64).unwrap())
        .collect();
    let find = |parent: &[PlaceId], mut id: PlaceId| -> PlaceId {
        let mut steps = 0usize;
        while steps <= max_place {
            let index = place_index(id);
            let Some(&next) = parent.get(index) else {
                break;
            };
            if next == id {
                break;
            }
            id = next;
            steps += 1;
        }
        id
    };
    let union = |parent: &mut [PlaceId], first: PlaceId, second: PlaceId| {
        let ra = find(parent, first);
        let rb = find(parent, second);
        if ra == rb {
            return false;
        }
        let (low, high) = if ra.get() < rb.get() {
            (ra, rb)
        } else {
            (rb, ra)
        };
        let high_index = place_index(high);
        if high_index < parent.len() {
            parent[high_index] = low;
            true
        } else {
            false
        }
    };

    let is_whole_or_referent = |path: &[terminal_psi::StructuralPathSegment]| {
        path.is_empty() || matches!(path, [terminal_psi::StructuralPathSegment::Referent])
    };
    let mut changed = true;
    while changed {
        changed = false;
        for block in &machine.blocks {
            for operation in &block.operations {
                if let OperationKind::EstablishReference { source, .. }
                | OperationKind::EstablishAccessReference { source, .. }
                | OperationKind::MoveStructuralValue { source } = &operation.kind
                    && is_whole_or_referent(&source.path)
                {
                    if let Some(result) = operation.result.as_structural() {
                        changed |= union(&mut parent, result.place, source.place);
                    }
                } else if let OperationKind::StoreStructuralField {
                    destination,
                    path,
                    field,
                    value,
                    ..
                } = &operation.kind
                    && is_whole_or_referent(path)
                    && field.is_none()
                    && is_whole_or_referent(&value.path)
                {
                    changed |= union(&mut parent, *destination, value.place);
                }
            }
            // Forward structural block arguments along successor edges.
            for (target, structural_arguments) in successor_structural_arguments(&block.terminator)
            {
                let Some(target_block) = block_of(machine, target) else {
                    continue;
                };
                for (param, argument) in target_block
                    .structural_parameters
                    .iter()
                    .zip(structural_arguments)
                {
                    if is_whole_or_referent(&argument.path) {
                        changed |= union(&mut parent, param.place, argument.place);
                    }
                }
            }
        }
    }
    let mut roots = vec![PlaceId::new(1).unwrap(); max_place + 1];
    for (index, slot) in roots.iter_mut().enumerate().skip(1) {
        let id = PlaceId::new(index as u64).unwrap();
        *slot = find(&parent, id);
    }
    roots
}

fn is_whole_or_referent_path(path: &[terminal_psi::StructuralPathSegment]) -> bool {
    path.is_empty() || matches!(path, [terminal_psi::StructuralPathSegment::Referent])
}

fn successor_structural_arguments(
    terminator: &Terminator,
) -> Vec<(BlockId, &[terminal_psi::StructuralArgument])> {
    match terminator {
        Terminator::Jump {
            target,
            structural_arguments,
            ..
        } => vec![(*target, structural_arguments.as_slice())],
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => vec![
            (when_true.target, when_true.structural_arguments.as_slice()),
            (
                when_false.target,
                when_false.structural_arguments.as_slice(),
            ),
        ],
        Terminator::StructuralCase { cases, .. } => cases
            .iter()
            .map(|arm| (arm.target, arm.structural_arguments.as_slice()))
            .collect(),
        Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => Vec::new(),
    }
}

fn successor_scalar_arguments(terminator: &Terminator) -> Vec<(BlockId, &[ValueId])> {
    match terminator {
        Terminator::Jump {
            target, arguments, ..
        } => vec![(*target, arguments.as_slice())],
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => vec![
            (when_true.target, when_true.arguments.as_slice()),
            (when_false.target, when_false.arguments.as_slice()),
        ],
        Terminator::StructuralCase { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => Vec::new(),
    }
}

/// Maps each `ValueId` produced by an atomic state observation (`Load`, `Swap`,
/// `ReadModifyWrite`) on a word in `machine` to that word's canonical root
/// `PlaceId`, propagating through block parameters.
fn atomic_observed_words(
    machine: &TerminalMachine,
    place_roots: &[PlaceId],
) -> Vec<Option<PlaceId>> {
    let mut maximum_value = 0usize;
    for param in &machine.parameters {
        maximum_value = maximum_value.max(value_index(param.id));
    }
    for block in &machine.blocks {
        for param in &block.parameters {
            maximum_value = maximum_value.max(value_index(param.id));
        }
        for operation in &block.operations {
            if let Some(scalar_result) = operation.result.as_scalar() {
                maximum_value = maximum_value.max(value_index(scalar_result.id));
            }
        }
    }
    let canonical = |place: PlaceId| -> PlaceId {
        place_roots
            .get(place_index(place))
            .copied()
            .unwrap_or(place)
    };
    let mut observed: Vec<Option<PlaceId>> = vec![None; maximum_value + 1];
    for block in &machine.blocks {
        for operation in &block.operations {
            if let OperationKind::AtomicAccess {
                place,
                path,
                event:
                    AtomicAccessEvent::Load { .. }
                    | AtomicAccessEvent::Swap { .. }
                    | AtomicAccessEvent::ReadModifyWrite { .. },
                ..
            } = &operation.kind
                && is_whole_or_referent_path(path)
                && let Some(scalar_result) = operation.result.as_scalar()
            {
                let slot_index = value_index(scalar_result.id);
                if slot_index < observed.len() {
                    observed[slot_index] = Some(canonical(*place));
                }
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for block in &machine.blocks {
            for (target, arguments) in successor_scalar_arguments(&block.terminator) {
                let Some(target_block) = block_of(machine, target) else {
                    continue;
                };
                for (param, &arg) in target_block.parameters.iter().zip(arguments) {
                    let argument_word = observed.get(value_index(arg)).copied().flatten();
                    let p_idx = value_index(param.id);
                    if let Some(word) = argument_word
                        && p_idx < observed.len()
                        && observed[p_idx].is_none()
                    {
                        observed[p_idx] = Some(word);
                        changed = true;
                    }
                }
            }
        }
    }
    observed
}

/// Verifies that `helper_id` is an authentic, acyclic 1-hop `concurrency/synchronization.omg`
/// parking helper that invokes both `AtomicParking::acquisition_progress()` and
/// `AtomicParking::wait(param_0, scalar_param_0)`.
fn verify_core_park_helper(module: &TerminalModule, helper_id: MachineId) -> bool {
    let Some(helper) = module.machine(helper_id) else {
        return false;
    };
    if !is_authentic_core_sync_machine(module, helper) {
        return false;
    }
    if terminal_semantics::control_graph::control_cycle_members(helper)
        .map_or(true, |cycles| !cycles.is_empty())
    {
        return false;
    }
    let Some(word_param) = helper
        .structural_parameters
        .first()
        .map(|param| param.place)
    else {
        return false;
    };
    let Some(expected_param) = helper.parameters.first().map(|param| param.id) else {
        return false;
    };
    let roots = canonical_place_roots(helper);
    let canonical = |place: PlaceId| roots.get(place_index(place)).copied().unwrap_or(place);
    let word_root = canonical(word_param);

    let mut calls_progress = false;
    let mut calls_wait_on_word = false;
    for block in &helper.blocks {
        for operation in &block.operations {
            if let OperationKind::BoundaryCall {
                boundary,
                arguments,
                structural_arguments,
                ..
            } = &operation.kind
            {
                if is_atomic_parking_boundary(module, *boundary, "acquisition_progress") {
                    calls_progress = true;
                }
                if is_atomic_parking_boundary(module, *boundary, "wait")
                    && structural_arguments.first().is_some_and(|arg| {
                        is_whole_or_referent_path(&arg.path) && canonical(arg.place) == word_root
                    })
                    && arguments.first() == Some(&expected_param)
                {
                    calls_wait_on_word = true;
                }
            }
        }
    }
    calls_progress && calls_wait_on_word
}

/// Checks if `block` executes a verified parked wait on an observed value of
/// some guarded atomic state word, returning that word's canonical `PlaceId`.
fn verified_parked_wait_word(
    module: &TerminalModule,
    block: &Block,
    place_roots: &[PlaceId],
    observed_words: &[Option<PlaceId>],
) -> Option<PlaceId> {
    let canonical = |place: PlaceId| {
        place_roots
            .get(place_index(place))
            .copied()
            .unwrap_or(place)
    };
    let mut block_calls_progress = false;
    for operation in &block.operations {
        if let OperationKind::BoundaryCall { boundary, .. } = &operation.kind
            && is_atomic_parking_boundary(module, *boundary, "acquisition_progress")
        {
            block_calls_progress = true;
        }
    }
    for operation in &block.operations {
        if let OperationKind::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            ..
        } = &operation.kind
            && block_calls_progress
            && is_atomic_parking_boundary(module, *boundary, "wait")
        {
            let word_argument = structural_arguments.first()?;
            if !is_whole_or_referent_path(&word_argument.path) {
                continue;
            }
            let expected_val = *arguments.first()?;
            let word_root = canonical(word_argument.place);
            if observed_words
                .get(value_index(expected_val))
                .copied()
                .flatten()
                == Some(word_root)
            {
                return Some(word_root);
            }
        } else if let Some(call) = operation.kind.module_invocation() {
            if !verify_core_park_helper(module, call.callee) {
                continue;
            }
            let word_argument = call.structural_arguments.first()?;
            if !is_whole_or_referent_path(&word_argument.path) {
                continue;
            }
            let expected_val = *call.arguments.first()?;
            let word_root = canonical(word_argument.place);
            if observed_words
                .get(value_index(expected_val))
                .copied()
                .flatten()
                == Some(word_root)
            {
                return Some(word_root);
            }
        }
    }
    None
}

fn is_mismatched_outcome_case(
    module: &TerminalModule,
    ty_id: semantic_vocabulary::StructuralTypeId,
    case_id: StructuralCaseId,
) -> bool {
    let Some(ty) = module.structural_type(ty_id) else {
        return false;
    };
    if !module
        .identities
        .text(ty.identity)
        .is_some_and(|name| name.contains("AtomicCompareExchangeOutcome"))
    {
        return false;
    }
    let StructuralTypeShape::Sum { cases } = &ty.shape else {
        return false;
    };
    cases.iter().any(|case| {
        case.id == case_id
            && module
                .identities
                .text(case.identity)
                .is_some_and(|name| name == "Mismatched" || name.ends_with("::Mismatched"))
    })
}

/// Checks whether `(pred_block, target_block)` is strictly the `prior != expected`
/// contention branch of a scalar `AtomicAccessEvent::CompareExchange` on a guarded
/// atomic word whose `expected` value was atomically observed from that same word.
fn cas_mismatch_predecessor_word(
    pred_block: &Block,
    target_block: BlockId,
    place_roots: &[PlaceId],
    observed_words: &[Option<PlaceId>],
) -> Option<PlaceId> {
    let canonical = |place: PlaceId| {
        place_roots
            .get(place_index(place))
            .copied()
            .unwrap_or(place)
    };
    let Terminator::Conditional {
        condition,
        when_true,
        when_false,
    } = &pred_block.terminator
    else {
        return None;
    };
    // Both arms targeting the same block would mean contention is not distinguished.
    if when_true.target == when_false.target {
        return None;
    }
    let taken_on_true = if when_true.target == target_block {
        true
    } else if when_false.target == target_block {
        false
    } else {
        return None;
    };

    // Unwrap an optional `BooleanNot` around the `IntegerEqual(prior, expected)` condition.
    let (eq_val, mismatch_is_true) = pred_block
        .operations
        .iter()
        .find_map(|operation| {
            if let OperationKind::BooleanNot { operand } = &operation.kind
                && operation
                    .result
                    .as_scalar()
                    .is_some_and(|scalar| scalar.id == *condition)
            {
                Some((*operand, true))
            } else {
                None
            }
        })
        .unwrap_or((*condition, false));
    if taken_on_true != mismatch_is_true {
        return None;
    }

    let (left, right) = pred_block.operations.iter().find_map(|operation| {
        if let OperationKind::IntegerEqual { left, right } = &operation.kind
            && operation
                .result
                .as_scalar()
                .is_some_and(|scalar| scalar.id == eq_val)
        {
            Some((*left, *right))
        } else {
            None
        }
    })?;

    for operation in &pred_block.operations {
        if let OperationKind::AtomicAccess {
            place,
            path: atomic_path,
            event: AtomicAccessEvent::CompareExchange { expected, .. },
            ..
        } = &operation.kind
            && is_whole_or_referent_path(atomic_path)
            && let Some(prior) = operation.result.as_scalar()
        {
            let matches_pair = (left == prior.id && right == *expected)
                || (left == *expected && right == prior.id);
            if !matches_pair {
                continue;
            }
            let word_root = canonical(*place);
            if observed_words
                .get(value_index(*expected))
                .copied()
                .flatten()
                == Some(word_root)
            {
                return Some(word_root);
            }
        }
    }
    None
}

/// Checks if `edge` out of `block` is strictly the `Mismatched` contention arm
/// of an `AtomicCompareExchange` on a guarded atomic state word whose `expected`
/// value came from an atomic observation of that same word.
fn verified_cas_contention_word(
    module: &TerminalModule,
    machine: &TerminalMachine,
    block: &Block,
    edge: EdgeId,
    place_roots: &[PlaceId],
    observed_words: &[Option<PlaceId>],
) -> Option<PlaceId> {
    let canonical = |place: PlaceId| {
        place_roots
            .get(place_index(place))
            .copied()
            .unwrap_or(place)
    };
    let Terminator::StructuralCase {
        source: case_place,
        path,
        cases,
        ..
    } = &block.terminator
    else {
        return None;
    };
    if !path.is_empty() {
        return None;
    }
    let arm = cases.iter().find(|arm| arm.edge == edge)?;
    let case_root = canonical(*case_place);

    // Path A: Direct structural `CompareExchange` producing the outcome in `block`.
    for operation in &block.operations {
        if let OperationKind::AtomicAccess {
            place,
            path: atomic_path,
            event: AtomicAccessEvent::CompareExchange { expected, .. },
            ..
        } = &operation.kind
            && is_whole_or_referent_path(atomic_path)
            && let Some(result) = operation.result.as_structural()
            && canonical(result.place) == case_root
        {
            if !is_mismatched_outcome_case(module, result.structural_type, arm.case) {
                return None;
            }
            let word_root = canonical(*place);
            if observed_words
                .get(value_index(*expected))
                .copied()
                .flatten()
                == Some(word_root)
            {
                return Some(word_root);
            }
        }
    }

    // Path B: Stage 05 lowered scalar-CAS diamond:
    //   `prior = CompareExchange(word, expected, ..)`
    //   `exchanged = IntegerEqual(prior, expected)`
    //   `Conditional(exchanged) -> [true: Exchanged, false: Mismatched]`
    //   -> `join(attempt)` -> `StructuralCase(attempt, Mismatched -> retry)`.
    // Reject if a caller could supply `case_root` as a machine parameter.
    if machine
        .structural_parameters
        .iter()
        .any(|param| canonical(param.place) == case_root)
    {
        return None;
    }

    let mut mismatched_ctor_blocks: Vec<BlockId> = Vec::new();
    for candidate_block in &machine.blocks {
        for operation in &candidate_block.operations {
            let Some(result) = operation.result.as_structural() else {
                continue;
            };
            if canonical(result.place) != case_root {
                continue;
            }
            if let OperationKind::EstablishScalarCase { result_case, .. }
            | OperationKind::EstablishStructuralCase { result_case, .. } = &operation.kind
            {
                if *result_case == arm.case {
                    if !is_mismatched_outcome_case(module, result.structural_type, arm.case) {
                        return None;
                    }
                    if !mismatched_ctor_blocks.contains(&candidate_block.id) {
                        mismatched_ctor_blocks.push(candidate_block.id);
                    }
                }
            } else if !matches!(
                &operation.kind,
                OperationKind::EstablishStructuralLocal {}
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::StoreStructuralField { .. }
            ) {
                // Unrecognized producer feeding `case_root`: fail closed.
                return None;
            }
        }
    }
    if mismatched_ctor_blocks.is_empty() {
        return None;
    }

    let mut guarded_word: Option<PlaceId> = None;
    for ctor_block in mismatched_ctor_blocks {
        if ctor_block == machine.entry {
            return None;
        }
        let mut pred_count = 0usize;
        for pred in &machine.blocks {
            if !pred.terminator.successor_targets().contains(&ctor_block) {
                continue;
            }
            pred_count += 1;
            let word =
                cas_mismatch_predecessor_word(pred, ctor_block, place_roots, observed_words)?;
            if let Some(existing) = guarded_word
                && existing != word
            {
                return None;
            }
            guarded_word = Some(word);
        }
        if pred_count == 0 {
            return None;
        }
    }
    guarded_word
}

/// Independently verifies Obligation 1 of synchronization-proved termination
/// for every `TerminalSynchronizationRetryCycle` in `machine`.
pub(crate) fn verify_retry_cycles(
    module: &TerminalModule,
    machine: &TerminalMachine,
    cycles: &[TerminalSynchronizationRetryCycle],
) -> Checked<()> {
    if !is_authentic_core_sync_machine(module, machine) {
        return Err(violation(
            machine.id,
            Construct::Machine,
            "synchronization-proved termination is restricted to sealed omega::core synchronization primitives",
        ));
    }
    if machine.contract.termination != semantic_vocabulary::Termination::Terminates {
        return Err(violation(
            machine.id,
            Construct::Machine,
            "synchronization retry witness requires a terminating machine contract",
        ));
    }
    let place_roots = canonical_place_roots(machine);
    let observed_words = atomic_observed_words(machine, &place_roots);

    for cycle in cycles {
        let mut guarded_word: Option<PlaceId> = None;
        let mut verified_witness_edges = 0usize;
        let mut control_flow_edges: Vec<(usize, usize)> = Vec::new();
        for edge in &cycle.edges {
            let Some(block) = block_of(machine, edge.source) else {
                return Err(violation(
                    machine.id,
                    Construct::Edge(edge.edge),
                    "synchronization retry edge references a missing source block",
                ));
            };
            match edge.kind {
                TerminalSynchronizationRetryKind::ControlFlow => {
                    let source_index = cycle.blocks.binary_search(&edge.source).map_err(|_| {
                        violation(
                            machine.id,
                            Construct::Edge(edge.edge),
                            "synchronization retry edge source outside cycle",
                        )
                    })?;
                    let target_index = cycle.blocks.binary_search(&edge.target).map_err(|_| {
                        violation(
                            machine.id,
                            Construct::Edge(edge.edge),
                            "synchronization retry edge target outside cycle",
                        )
                    })?;
                    control_flow_edges.push((source_index, target_index));
                }
                TerminalSynchronizationRetryKind::ParkedWait => {
                    let Some(word) =
                        verified_parked_wait_word(module, block, &place_roots, &observed_words)
                    else {
                        return Err(violation(
                            machine.id,
                            Construct::Edge(edge.edge),
                            "parked synchronization retry edge lacks a verified AtomicParking::wait on the observed atomic state word with SynchronizationAcquisition progress",
                        ));
                    };
                    if let Some(existing) = guarded_word
                        && existing != word
                    {
                        return Err(violation(
                            machine.id,
                            Construct::Edge(edge.edge),
                            "synchronization retry cycle parks on a different atomic state word",
                        ));
                    }
                    guarded_word = Some(word);
                    verified_witness_edges += 1;
                }
                TerminalSynchronizationRetryKind::CompareExchangeContention => {
                    let Some(word) = verified_cas_contention_word(
                        module,
                        machine,
                        block,
                        edge.edge,
                        &place_roots,
                        &observed_words,
                    ) else {
                        return Err(violation(
                            machine.id,
                            Construct::Edge(edge.edge),
                            "compare-exchange contention retry edge must follow AtomicCompareExchangeOutcome::Mismatched on the observed atomic state word",
                        ));
                    };
                    if let Some(existing) = guarded_word
                        && existing != word
                    {
                        return Err(violation(
                            machine.id,
                            Construct::Edge(edge.edge),
                            "compare-exchange contention retry guards a different atomic state word",
                        ));
                    }
                    guarded_word = Some(word);
                    verified_witness_edges += 1;
                }
            }
        }
        if verified_witness_edges == 0 {
            return Err(violation(
                machine.id,
                cycle
                    .blocks
                    .first()
                    .copied()
                    .map_or(Construct::Machine, Construct::Block),
                "synchronization retry cycle has no verified parked wait or compare-exchange contention edge",
            ));
        }
        let graph =
            CsrGraph::from_edges(cycle.blocks.len(), &control_flow_edges).ok_or_else(|| {
                violation(
                    machine.id,
                    Construct::Machine,
                    "invalid synchronization retry control graph dimensions",
                )
            })?;
        if !graph.is_acyclic() {
            return Err(violation(
                machine.id,
                cycle
                    .blocks
                    .first()
                    .copied()
                    .map_or(Construct::Machine, Construct::Block),
                "synchronization retry cycle contains an unguarded retry path without parked wait or compare-exchange contention",
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use language_core::atomic::MemoryOrdering;
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryRequirementKind, ContractId, IntegerSign, IntegerType,
        OperationId, ScalarType, StructuralCaseId, StructuralPlaceKind, StructuralTypeId,
        Termination,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
        MachineContract, NominalDeclarationIdentity, Operation, OperationResult,
        RegisterTargetApplicability, StructuralAccess, StructuralArgument,
        StructuralCaseDeclaration, StructuralCaseSuccessorEdge, StructuralMultiplicity,
        StructuralOperationResult, StructuralParameterDeclaration, StructuralPlaceDeclaration,
        StructuralRecordStorage, StructuralTypeDeclaration, TerminalIdentityIndex,
        TerminalIdentityTableBuilder, TerminalSynchronizationRetryEdge, ValueDeclaration,
    };

    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).unwrap()
    }

    fn u64_scalar() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn sync_module_fixture(authentic: bool, include_progress: bool) -> (TerminalModule, PlaceId) {
        let mut identities = TerminalIdentityTableBuilder::default();
        let owner = if authentic {
            core_sync_owner_atom().to_owned()
        } else {
            String::from("pkg(untrusted)")
        };
        let machine_ident = identities.intern(&format!(
            "nominal({owner},path(concurrency/synchronization.omg::reserve))"
        ));
        let state_ident = identities.intern(&format!(
            "nominal({owner},path(concurrency/synchronization.omg::reserve::entry))"
        ));
        let parking_sem = identities.intern("toolchain::AtomicParking");
        let wait_call = identities.intern("AtomicParking::wait");
        let prog_call = identities.intern("AtomicParking::acquisition_progress");
        let atomic_ty_ident = identities.intern("toolchain::AtomicU64");
        let outcome_ty_ident = identities.intern("toolchain::AtomicCompareExchangeOutcome");
        let mismatched_ident = identities.intern("AtomicCompareExchangeOutcome::Mismatched");
        let exchanged_ident = identities.intern("AtomicCompareExchangeOutcome::Exchanged");

        let mut module = TerminalModule::declarations();
        module.identities = identities.build();

        let atomic_type = id::<StructuralTypeId>(1);
        let outcome_type = id::<StructuralTypeId>(2);
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: atomic_ty_ident,
                quotient_carrier: None,
                id: atomic_type,
                identity: atomic_ty_ident,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: outcome_ty_ident,
                quotient_carrier: None,
                id: outcome_type,
                identity: outcome_ty_ident,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: mismatched_ident,
                            id: id::<StructuralCaseId>(1),
                            identity: mismatched_ident,
                            fields: Vec::new(),
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: exchanged_ident,
                            id: id::<StructuralCaseId>(2),
                            identity: exchanged_ident,
                            fields: Vec::new(),
                        },
                    ],
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });

        let make_boundary =
            |bid: u64, callable: TerminalIdentityIndex| BoundaryMachineDeclaration {
                id: id::<BoundaryMachineId>(bid),
                declaration: Some(CheckedBoundaryCallable {
                    service_declaration: [1; 32],
                    source: CheckedMachineDeclaration {
                        crypto_round: None,
                        machine: NominalDeclarationIdentity::new(callable),
                        state: NominalDeclarationIdentity::new(callable),
                        semantic_declaration: parking_sem,
                        parameter_types: Vec::new(),
                        callable,
                        result_type: parking_sem,
                        contract: [1; 32],
                        published_may_suspend: false,
                        published_may_block: bid == 1,
                        specialization: None,
                    },
                    execution: CheckedBoundaryExecution::Provider,
                    method_arguments: Vec::new(),
                    operational_dependencies: None,
                }),
                numeric_intrinsic: None,
                role: BoundaryDeclarationRole::Callable,
                kind: BoundaryRequirementKind::Trait,
                completion: BoundaryCompletion::NormalReturn,
                unconditional_termination: true,
                identity: callable,
                owner: NominalDeclarationIdentity::new(parking_sem),
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                result_lifetimes: None,
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
            };
        module
            .interfaces
            .boundary_machines
            .push(make_boundary(1, wait_call));
        module
            .interfaces
            .boundary_machines
            .push(make_boundary(2, prog_call));

        let word_place = id::<PlaceId>(1);
        let mut contract = MachineContract::empty(id::<ContractId>(1));
        contract.termination = Termination::Terminates;
        contract.declaration = Some(CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(machine_ident),
            state: NominalDeclarationIdentity::new(state_ident),
            semantic_declaration: machine_ident,
            parameter_types: Vec::new(),
            callable: machine_ident,
            result_type: machine_ident,
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: true,
            specialization: None,
        });
        contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place: word_place,
                position: 0,
                structural_type: atomic_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });

        let mut operations = vec![Operation::unsuspended(
            id::<OperationId>(1),
            OperationResult::Scalar(ValueDeclaration {
                id: id::<ValueId>(1),
                scalar_type: u64_scalar(),
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::AtomicAccess {
                place: word_place,
                path: Vec::new(),
                event: AtomicAccessEvent::Load {
                    ordering: MemoryOrdering::Receive,
                },
                resident_obligation: None,
            },
        )];
        if include_progress {
            operations.push(Operation::unsuspended(
                id::<OperationId>(2),
                OperationResult::Unit,
                OperationKind::BoundaryCall {
                    boundary: id::<BoundaryMachineId>(2),
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    completion_receipts: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            ));
        }
        operations.push(Operation::unsuspended(
            id::<OperationId>(3),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: id::<BoundaryMachineId>(1),
                arguments: vec![id::<ValueId>(1)].into(),
                structural_arguments: vec![StructuralArgument::whole(
                    word_place,
                    StructuralAccess::SharedBorrow,
                )]
                .into(),
                completion_receipts: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
            },
        ));

        let machine = TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: id::<MachineId>(1),
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: word_place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: id::<BlockId>(1),
            blocks: vec![Block {
                id: id::<BlockId>(1),
                parameters: Default::default(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: operations.into(),
                terminator: Terminator::Jump {
                    edge: id::<EdgeId>(1),
                    target: id::<BlockId>(1),
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                },
                assembly_exit: None,
            }]
            .into(),
            contract,
        };
        module.machines.push(machine);
        (module, word_place)
    }

    #[test]
    fn authentic_parked_wait_retry_admits_and_forged_or_missing_progress_rejects() {
        let cycle = vec![TerminalSynchronizationRetryCycle {
            blocks: vec![id(1)],
            edges: vec![TerminalSynchronizationRetryEdge {
                edge: id(1),
                source: id(1),
                target: id(1),
                kind: TerminalSynchronizationRetryKind::ParkedWait,
            }],
        }];
        let (good, _) = sync_module_fixture(true, true);
        assert!(verify_retry_cycles(&good, &good.machines[0], &cycle).is_ok());

        let (forged, _) = sync_module_fixture(false, true);
        assert!(verify_retry_cycles(&forged, &forged.machines[0], &cycle).is_err());

        let (no_progress, _) = sync_module_fixture(true, false);
        assert!(verify_retry_cycles(&no_progress, &no_progress.machines[0], &cycle).is_err());
    }

    #[test]
    fn unguarded_busy_spin_rejects_even_in_authentic_core_synchronization() {
        let (mut module, _) = sync_module_fixture(true, true);
        // Strip the park call, leaving a bare ControlFlow self-loop.
        module.machines[0].blocks[0].operations.truncate(1);
        let cycle = vec![TerminalSynchronizationRetryCycle {
            blocks: vec![id(1)],
            edges: vec![TerminalSynchronizationRetryEdge {
                edge: id(1),
                source: id(1),
                target: id(1),
                kind: TerminalSynchronizationRetryKind::ControlFlow,
            }],
        }];
        assert!(verify_retry_cycles(&module, &module.machines[0], &cycle).is_err());
    }

    #[test]
    fn cas_contention_admits_mismatched_arm_and_rejects_exchanged_arm() {
        let (mut module, word_place) = sync_module_fixture(true, true);
        let outcome_place = id::<PlaceId>(2);
        let outcome_type = id::<StructuralTypeId>(2);
        module.machines[0]
            .structural_places
            .push(StructuralPlaceDeclaration {
                id: outcome_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: id::<OperationId>(4),
                    structural_type: outcome_type,
                },
            });
        // Replace park ops with CompareExchange + StructuralCase(Mismatched -> self, Exchanged -> block 2).
        module.machines[0].blocks[0].operations.truncate(1);
        module.machines[0].blocks[0]
            .operations
            .push(Operation::unsuspended(
                id::<OperationId>(4),
                OperationResult::Structural(terminal_psi::SlabItem::new(
                    StructuralOperationResult {
                        place: outcome_place,
                        structural_type: outcome_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                )),
                OperationKind::AtomicAccess {
                    place: word_place,
                    path: Vec::new(),
                    event: AtomicAccessEvent::CompareExchange {
                        expected: id::<ValueId>(1),
                        replacement: id::<ValueId>(1),
                        success: MemoryOrdering::Receive,
                        failure: MemoryOrdering::NoOrdering,
                    },
                    resident_obligation: None,
                },
            ));
        module.machines[0].blocks[0].terminator = Terminator::StructuralCase {
            source: outcome_place,
            path: Vec::new(),
            cases: vec![
                StructuralCaseSuccessorEdge {
                    edge: id::<EdgeId>(1),
                    target: id::<BlockId>(1),
                    case: id::<StructuralCaseId>(1), // Mismatched
                    payload_fields: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new().into(),
                },
                StructuralCaseSuccessorEdge {
                    edge: id::<EdgeId>(2),
                    target: id::<BlockId>(2),
                    case: id::<StructuralCaseId>(2), // Exchanged
                    payload_fields: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: Vec::new().into(),
                },
            ],
        };
        let mismatched_cycle = vec![TerminalSynchronizationRetryCycle {
            blocks: vec![id(1)],
            edges: vec![TerminalSynchronizationRetryEdge {
                edge: id(1),
                source: id(1),
                target: id(1),
                kind: TerminalSynchronizationRetryKind::CompareExchangeContention,
            }],
        }];
        assert!(verify_retry_cycles(&module, &module.machines[0], &mismatched_cycle).is_ok());

        // Flip edge 1 to Exchanged (case 2): must reject!
        if let Terminator::StructuralCase { cases, .. } =
            &mut module.machines[0].blocks[0].terminator
        {
            cases[0].case = id::<StructuralCaseId>(2);
        }
        assert!(verify_retry_cycles(&module, &module.machines[0], &mismatched_cycle).is_err());
    }

    #[test]
    fn scalar_cas_diamond_admits_when_false_mismatched_and_rejects_swapped_arms() {
        let (mut module, word_place) = sync_module_fixture(true, true);
        let outcome_type = id::<StructuralTypeId>(2);
        let yes_place = id::<PlaceId>(2);
        let no_place = id::<PlaceId>(3);
        let join_place = id::<PlaceId>(4);
        let machine = &mut module.machines[0];
        machine.structural_places.extend([
            StructuralPlaceDeclaration {
                id: yes_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: id::<OperationId>(6),
                    structural_type: outcome_type,
                },
            },
            StructuralPlaceDeclaration {
                id: no_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: id::<OperationId>(7),
                    structural_type: outcome_type,
                },
            },
            StructuralPlaceDeclaration {
                id: join_place,
                kind: StructuralPlaceKind::BlockParameter {
                    block: id::<BlockId>(4),
                    position: 0,
                },
            },
        ]);
        // Block 1: load -> CompareExchange (scalar prior) -> IntegerEqual(prior, observed) -> Conditional(when_true: B2, when_false: B3)
        machine.blocks[0].operations.truncate(1);
        machine.blocks[0].operations.push(Operation::unsuspended(
            id::<OperationId>(4),
            OperationResult::Scalar(ValueDeclaration {
                id: id::<ValueId>(2),
                scalar_type: u64_scalar(),
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::AtomicAccess {
                place: word_place,
                path: Vec::new(),
                event: AtomicAccessEvent::CompareExchange {
                    expected: id::<ValueId>(1),
                    replacement: id::<ValueId>(1),
                    success: MemoryOrdering::Receive,
                    failure: MemoryOrdering::NoOrdering,
                },
                resident_obligation: None,
            },
        ));
        machine.blocks[0].operations.push(Operation::unsuspended(
            id::<OperationId>(5),
            OperationResult::Scalar(ValueDeclaration {
                id: id::<ValueId>(3),
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::IntegerEqual {
                left: id::<ValueId>(2),
                right: id::<ValueId>(1),
            },
        ));
        let empty_edge = |eid: u64, target: u64| terminal_psi::SuccessorEdge {
            edge: id::<EdgeId>(eid),
            target: id::<BlockId>(target),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            cleanup_actions: Vec::new().into(),
        };
        machine.blocks[0].terminator = Terminator::Conditional {
            condition: id::<ValueId>(3),
            when_true: empty_edge(1, 2).into(),
            when_false: empty_edge(2, 3).into(),
        };
        let plain_res = |place: PlaceId| {
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place,
                structural_type: outcome_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            }))
        };
        // Block 2 (Exchanged branch) -> Jump B4(yes_place)
        machine.blocks.push(Block {
            id: id::<BlockId>(2),
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                id::<OperationId>(6),
                plain_res(yes_place),
                OperationKind::EstablishScalarCase {
                    result_case: id::<StructuralCaseId>(2),
                    fields: Vec::new(),
                },
            )]
            .into(),
            terminator: Terminator::Jump {
                edge: id::<EdgeId>(3),
                target: id::<BlockId>(4),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument::whole(
                    yes_place,
                    StructuralAccess::Owned,
                )]
                .into(),
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        });
        // Block 3 (Mismatched branch) -> Jump B4(no_place)
        machine.blocks.push(Block {
            id: id::<BlockId>(3),
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                id::<OperationId>(7),
                plain_res(no_place),
                OperationKind::EstablishScalarCase {
                    result_case: id::<StructuralCaseId>(1),
                    fields: Vec::new(),
                },
            )]
            .into(),
            terminator: Terminator::Jump {
                edge: id::<EdgeId>(4),
                target: id::<BlockId>(4),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument::whole(
                    no_place,
                    StructuralAccess::Owned,
                )]
                .into(),
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        });
        // Block 4 (join) -> StructuralCase(Mismatched -> B1, Exchanged -> B5)
        machine.blocks.push(Block {
            id: id::<BlockId>(4),
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: vec![StructuralParameterDeclaration {
                place: join_place,
                position: 0,
                structural_type: outcome_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }]
            .into(),
            operations: Default::default(),
            terminator: Terminator::StructuralCase {
                source: join_place,
                path: Vec::new(),
                cases: vec![
                    StructuralCaseSuccessorEdge {
                        edge: id::<EdgeId>(5),
                        target: id::<BlockId>(1),
                        case: id::<StructuralCaseId>(1), // Mismatched -> retry B1
                        payload_fields: Vec::new(),
                        structural_arguments: Vec::new(),
                        cleanup_actions: Vec::new().into(),
                    },
                    StructuralCaseSuccessorEdge {
                        edge: id::<EdgeId>(6),
                        target: id::<BlockId>(5),
                        case: id::<StructuralCaseId>(2), // Exchanged -> exit B5
                        payload_fields: Vec::new(),
                        structural_arguments: Vec::new(),
                        cleanup_actions: Vec::new().into(),
                    },
                ],
            },
            assembly_exit: None,
        });
        let cycle = vec![TerminalSynchronizationRetryCycle {
            blocks: vec![id(1), id(2), id(3), id(4)],
            edges: vec![
                TerminalSynchronizationRetryEdge {
                    edge: id(1),
                    source: id(1),
                    target: id(2),
                    kind: TerminalSynchronizationRetryKind::ControlFlow,
                },
                TerminalSynchronizationRetryEdge {
                    edge: id(2),
                    source: id(1),
                    target: id(3),
                    kind: TerminalSynchronizationRetryKind::ControlFlow,
                },
                TerminalSynchronizationRetryEdge {
                    edge: id(3),
                    source: id(2),
                    target: id(4),
                    kind: TerminalSynchronizationRetryKind::ControlFlow,
                },
                TerminalSynchronizationRetryEdge {
                    edge: id(4),
                    source: id(3),
                    target: id(4),
                    kind: TerminalSynchronizationRetryKind::ControlFlow,
                },
                TerminalSynchronizationRetryEdge {
                    edge: id(5),
                    source: id(4),
                    target: id(1),
                    kind: TerminalSynchronizationRetryKind::CompareExchangeContention,
                },
            ],
        }];
        assert!(verify_retry_cycles(&module, &module.machines[0], &cycle).is_ok());

        // Swap Conditional arms so Mismatched (B3) is fed by `when_true` (`prior == expected`): must reject!
        if let Terminator::Conditional {
            when_true,
            when_false,
            ..
        } = &mut module.machines[0].blocks[0].terminator
        {
            std::mem::swap(&mut when_true.target, &mut when_false.target);
        }
        assert!(verify_retry_cycles(&module, &module.machines[0], &cycle).is_err());
    }
}
