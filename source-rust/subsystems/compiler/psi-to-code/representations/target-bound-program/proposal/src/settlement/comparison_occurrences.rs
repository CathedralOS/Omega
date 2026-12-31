use std::borrow::Cow;
// Validates IEEE float and integer comparison occurrence proposals against a Terminal module and execution scope.

use native_intrinsics::{CompilerNumericType, CompilerPrimitiveIntegerComparisonOperation};
use semantic_vocabulary::{IntegerType, ScalarType};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalIeeeFloatComparisonOccurrenceProposal {
    pub terminal_machine: semantic_vocabulary::MachineId,
    pub terminal_operation: semantic_vocabulary::OperationId,
    pub provider_plan_index: usize, // Index into the selected provider plans slice.
    pub provider_plan_commitment: semantic_vocabulary::provider_identity::ProviderPlanDigest, // Must match the identity digest of `plans[provider_plan_index]`.
    pub comparison: semantic_vocabulary::IeeeFloatComparisonOperation,
    pub format: semantic_vocabulary::IeeeFloatFormat,
}

impl TerminalIeeeFloatComparisonOccurrenceProposal {
    pub fn execution_identity(&self) -> native_intrinsics::CompilerIntrinsicExecutionIdentity {
        use native_intrinsics::CompilerPrimitiveFloatBinaryOperation as Execution;
        use semantic_vocabulary::IeeeFloatComparisonOperation as Comparison;
        native_intrinsics::CompilerIntrinsicExecutionIdentity::PrimitiveFloatBinary {
            operation: match self.comparison {
                Comparison::Equal => Execution::Equal,
                Comparison::NotEqual => Execution::NotEqual,
                Comparison::Less => Execution::Less,
                Comparison::LessOrEqual => Execution::LessOrEqual,
                Comparison::Greater => Execution::Greater,
                Comparison::GreaterOrEqual => Execution::GreaterOrEqual,
            },
            format: match self.format {
                semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                    numerics::intrinsics::FloatFormat::F32
                }
                semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                    numerics::intrinsics::FloatFormat::F64
                }
            },
        }
    }

    pub fn validate_roster(
        module: &terminal_psi::TerminalModule,
        plans: &[build_providers::plans::ProviderPlan],
        occurrences: &[Self],
        execution_machines: &[semantic_vocabulary::MachineId],
    ) -> Result<(), &'static str> {
        Self::validate_roster_with_digests(module, plans, None, occurrences, execution_machines)
    }

    pub fn validate_roster_with_digests(
        module: &terminal_psi::TerminalModule,
        plans: &[build_providers::plans::ProviderPlan],
        plan_digests: Option<&[semantic_vocabulary::provider_identity::ProviderPlanDigest]>,
        occurrences: &[Self],
        execution_machines: &[semantic_vocabulary::MachineId],
    ) -> Result<(), &'static str> {
        validate_comparison_scope(module, execution_machines)?;
        let scope_membership = DenseExecutionScope::new(execution_machines);
        let workers = worker_budget::current_workers().max(1);
        fn scan_slot_range<'module>(
            module: &'module terminal_psi::TerminalModule,
            scope_membership: &DenseExecutionScope<'_>,
            start_slot: usize,
            chunk: &'module [terminal_psi::TerminalMachine],
        ) -> Vec<(
            usize,
            &'module terminal_psi::TerminalMachine,
            Cow<'module, terminal_psi::Operation>,
        )> {
            let mut found = Vec::new();
            for (offset, machine) in chunk.iter().enumerate() {
                if !scope_membership.contains(machine.id) {
                    continue;
                }
                let slot = start_slot + offset;
                if let Some((slab, span)) = module.machine_body(slot) {
                    for op_row in slab.ops(span) {
                        if op_row.op_tag()
                            == Some(terminal_psi::machines::body_slab::OpTag::IeeeFloatCompare)
                        {
                            found.push((slot, machine, Cow::Owned(op_row.decode_operation(slab))));
                        }
                    }
                } else {
                    for block in &machine.blocks {
                        for operation in &block.operations {
                            if matches!(
                                operation.kind,
                                terminal_psi::OperationKind::IeeeFloatCompare { .. }
                            ) {
                                found.push((slot, machine, Cow::Borrowed(operation)));
                            }
                        }
                    }
                }
            }
            found
        }
        let comparisons = if workers <= 1 || module.machines.len() < 64 {
            scan_slot_range(module, &scope_membership, 0, &module.machines)
        } else {
            use worker_budget::prelude::*;
            let chunk_size = module.machines.len().div_ceil(workers).max(1);
            let chunks = module
                .machines
                .par_chunks(chunk_size)
                .enumerate()
                .map(|(chunk_index, chunk)| {
                    scan_slot_range(module, &scope_membership, chunk_index * chunk_size, chunk)
                })
                .collect_vec();
            let mut combined = Vec::with_capacity(chunks.iter().map(Vec::len).sum());
            for chunk in chunks {
                combined.extend(chunk);
            }
            combined
        };
        Self::validate_scanned(
            module,
            plans,
            plan_digests,
            occurrences,
            execution_machines,
            comparisons,
        )
    }

    pub(super) fn validate_scanned<'module>(
        module: &'module terminal_psi::TerminalModule,
        plans: &[build_providers::plans::ProviderPlan],
        plan_digests: Option<&[semantic_vocabulary::provider_identity::ProviderPlanDigest]>,
        occurrences: &[Self],
        execution_machines: &[semantic_vocabulary::MachineId],
        mut comparisons: Vec<(
            usize,
            &'module terminal_psi::TerminalMachine,
            Cow<'module, terminal_psi::Operation>,
        )>,
    ) -> Result<(), &'static str> {
        let scope_membership = DenseExecutionScope::new(execution_machines);
        let workers = worker_budget::current_workers().max(1);
        if comparisons.len() != occurrences.len() {
            return Err(
                "Terminal proposal must retain every IEEE comparison occurrence exactly once",
            );
        }
        if occurrences.is_empty() {
            return Ok(());
        }
        if comparisons.len() > 1
            && !comparisons.is_sorted_by_key(|(_, machine, operation)| (machine.id, operation.id))
        {
            comparisons.sort_unstable_by_key(|(_, machine, operation)| (machine.id, operation.id));
        }
        let mut computed_digests: Vec<
            Option<semantic_vocabulary::provider_identity::ProviderPlanDigest>,
        > = if plan_digests.is_some_and(|digests| digests.len() == plans.len()) {
            Vec::new()
        } else {
            vec![None; plans.len()]
        };
        let mut seen = FlatUniqueOccurrenceSet::with_capacity(occurrences.len());
        for occurrence in occurrences {
            if !scope_membership.contains(occurrence.terminal_machine) {
                return Err("comparison occurrence belongs to another execution scope");
            }
            if !seen.insert((occurrence.terminal_machine, occurrence.terminal_operation)) {
                return Err("Terminal proposal repeats an IEEE comparison occurrence");
            }
            let digest = plan_digest_at(
                plans,
                plan_digests,
                &mut computed_digests,
                occurrence.provider_plan_index,
            )
            .ok_or("Terminal IEEE comparison names an absent selected plan")?;
            if digest != occurrence.provider_plan_commitment {
                return Err("Terminal IEEE comparison changed its selected plan");
            }
        }
        let validate_chunk = |chunk: &[Self]| -> Result<(), &'static str> {
            let mut current_scalars: Option<(
                *const terminal_psi::TerminalMachine,
                Vec<(semantic_vocabulary::ValueId, ScalarType)>,
            )> = None;
            for occurrence in chunk {
                let key = (occurrence.terminal_machine, occurrence.terminal_operation);
                let first = comparisons
                    .partition_point(|(_, machine, operation)| (machine.id, operation.id) < key);
                let Some((machine_slot, machine, operation)) = comparisons.get(first) else {
                    return Err("Terminal IEEE comparison does not name one exact operation");
                };
                if (machine.id, operation.id) != key
                    || comparisons.get(first + 1).is_some_and(
                        |(_, other_machine, other_operation)| {
                            (other_machine.id, other_operation.id) == key
                        },
                    )
                {
                    return Err("Terminal IEEE comparison does not name one exact operation");
                }
                let terminal_psi::OperationKind::IeeeFloatCompare {
                    comparison,
                    left,
                    right,
                } = operation.kind
                else {
                    return Err("Terminal IEEE comparison changed operation kind");
                };
                if comparison != occurrence.comparison
                    || !operation.result.scalar().is_some_and(|result| {
                        matches!(result.scalar_type, ScalarType::BooleanBits(_))
                    })
                {
                    return Err("Terminal IEEE comparison changed operation or result type");
                }
                let machine_pointer = *machine as *const terminal_psi::TerminalMachine;
                if !current_scalars
                    .as_ref()
                    .is_some_and(|(pointer, _)| *pointer == machine_pointer)
                {
                    current_scalars = Some((
                        machine_pointer,
                        sorted_scalar_declarations(module, *machine_slot, machine),
                    ));
                }
                let scalars = &current_scalars.as_ref().expect("populated").1;
                for operand in [left, right] {
                    if unique_scalar_type(scalars, operand)
                        != Some(ScalarType::IeeeFloat(occurrence.format))
                    {
                        return Err("Terminal IEEE comparison changed operand format or identity");
                    }
                }
            }
            Ok(())
        };
        if workers <= 1 || occurrences.len() < 64 {
            validate_chunk(occurrences)?;
        } else {
            use worker_budget::prelude::*;
            let chunk_size = occurrences.len().div_ceil(workers).max(1);
            let outcomes = occurrences
                .par_chunks(chunk_size)
                .map(validate_chunk)
                .collect_vec();
            for outcome in outcomes {
                outcome?;
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalIntegerComparisonOccurrenceProposal {
    pub terminal_machine: semantic_vocabulary::MachineId,
    pub terminal_operation: semantic_vocabulary::OperationId,
    pub provider_plan_index: usize, // Index into the selected provider plans slice.
    pub provider_plan_commitment: semantic_vocabulary::provider_identity::ProviderPlanDigest, // Must match the identity digest of `plans[provider_plan_index]`.
    pub comparison: CompilerPrimitiveIntegerComparisonOperation,
    pub integer_type: CompilerNumericType, // Must be `CompilerNumericType::Integer` with a fixed carrier.
}

impl TerminalIntegerComparisonOccurrenceProposal {
    pub fn execution_identity(
        &self,
    ) -> Option<native_intrinsics::CompilerIntrinsicExecutionIdentity> {
        self.scalar_type()?;
        Some(
            native_intrinsics::CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison {
                operation: self.comparison,
                integer_type: self.integer_type,
            },
        )
    }

    fn scalar_type(&self) -> Option<ScalarType> {
        let CompilerNumericType::Integer(carrier) = self.integer_type else {
            return None;
        };
        IntegerType::from_fixed(carrier).map(ScalarType::Integer)
    }

    pub fn validate_roster(
        module: &terminal_psi::TerminalModule,
        plans: &[build_providers::plans::ProviderPlan],
        occurrences: &[Self],
        execution_machines: &[semantic_vocabulary::MachineId],
    ) -> Result<(), &'static str> {
        Self::validate_roster_with_digests(module, plans, None, occurrences, execution_machines)
    }

    pub fn validate_roster_with_digests(
        module: &terminal_psi::TerminalModule,
        plans: &[build_providers::plans::ProviderPlan],
        plan_digests: Option<&[semantic_vocabulary::provider_identity::ProviderPlanDigest]>,
        occurrences: &[Self],
        execution_machines: &[semantic_vocabulary::MachineId],
    ) -> Result<(), &'static str> {
        validate_comparison_scope(module, execution_machines)?;
        Self::validate_in_scope(module, plans, plan_digests, occurrences, execution_machines)
    }

    pub(super) fn validate_in_scope(
        module: &terminal_psi::TerminalModule,
        plans: &[build_providers::plans::ProviderPlan],
        plan_digests: Option<&[semantic_vocabulary::provider_identity::ProviderPlanDigest]>,
        occurrences: &[Self],
        execution_machines: &[semantic_vocabulary::MachineId],
    ) -> Result<(), &'static str> {
        if occurrences.is_empty() {
            return Ok(());
        }
        let scope_membership = DenseExecutionScope::new(execution_machines);
        let mut machines_by_id = module
            .machines
            .iter()
            .enumerate()
            .map(|(slot, machine)| (machine.id, slot, machine))
            .collect::<Vec<_>>();
        if machines_by_id.len() > 1 && !machines_by_id.is_sorted_by_key(|(id, _, _)| *id) {
            machines_by_id.sort_unstable_by_key(|(id, _, _)| *id);
        }
        let mut computed_digests: Vec<
            Option<semantic_vocabulary::provider_identity::ProviderPlanDigest>,
        > = if plan_digests.is_some_and(|digests| digests.len() == plans.len()) {
            Vec::new()
        } else {
            vec![None; plans.len()]
        };
        let mut seen = FlatUniqueOccurrenceSet::with_capacity(occurrences.len());
        for occurrence in occurrences {
            if !scope_membership.contains(occurrence.terminal_machine) {
                return Err("comparison occurrence belongs to another execution scope");
            }
            if !seen.insert((occurrence.terminal_machine, occurrence.terminal_operation)) {
                return Err("Terminal proposal repeats an integer comparison occurrence");
            }
            let digest = plan_digest_at(
                plans,
                plan_digests,
                &mut computed_digests,
                occurrence.provider_plan_index,
            )
            .ok_or("Terminal integer comparison names an absent selected plan")?;
            if digest != occurrence.provider_plan_commitment {
                return Err("Terminal integer comparison changed its selected plan");
            }
        }
        let validate_chunk = |chunk: &[Self]| -> Result<(), &'static str> {
            let mut current_machine: Option<IndexedComparisonMachine<'_>> = None;
            for occurrence in chunk {
                let first =
                    machines_by_id.partition_point(|(id, _, _)| *id < occurrence.terminal_machine);
                let mut matching_machines = machines_by_id[first..]
                    .iter()
                    .take_while(|(id, _, _)| *id == occurrence.terminal_machine)
                    .map(|&(_, slot, machine)| (slot, machine));
                let Some((first_slot, first_machine)) = matching_machines.next() else {
                    return Err("Terminal integer comparison does not name one exact operation");
                };
                let (machine_slot, machine, operation, indexed) = if matching_machines
                    .next()
                    .is_none()
                {
                    let machine_pointer = first_machine as *const terminal_psi::TerminalMachine;
                    if !current_machine
                        .as_ref()
                        .is_some_and(|entry| entry.machine_ptr == machine_pointer)
                    {
                        current_machine = Some(IndexedComparisonMachine::new(
                            module,
                            first_slot,
                            first_machine,
                        ));
                    }
                    let entry = current_machine.as_ref().expect("populated");
                    let operation = entry
                        .unique_operation(occurrence.terminal_operation)
                        .ok_or("Terminal integer comparison does not name one exact operation")?;
                    (
                        first_slot,
                        first_machine,
                        Cow::Borrowed(operation),
                        Some(entry),
                    )
                } else {
                    let mut found: Option<(
                        usize,
                        &terminal_psi::TerminalMachine,
                        Cow<'_, terminal_psi::Operation>,
                    )> = None;
                    for &(_, slot, candidate_machine) in machines_by_id[first..]
                        .iter()
                        .take_while(|(id, _, _)| *id == occurrence.terminal_machine)
                    {
                        if let Some((slab, span)) = module.machine_body(slot) {
                            for op_row in slab.ops(span) {
                                if op_row.header(slab).id == occurrence.terminal_operation {
                                    if found.is_some() {
                                        return Err(
                                            "Terminal integer comparison does not name one exact operation",
                                        );
                                    }
                                    found = Some((
                                        slot,
                                        candidate_machine,
                                        Cow::Owned(op_row.decode_operation(slab)),
                                    ));
                                }
                            }
                        } else {
                            for block in &candidate_machine.blocks {
                                for candidate_op in &block.operations {
                                    if candidate_op.id == occurrence.terminal_operation {
                                        if found.is_some() {
                                            return Err(
                                                "Terminal integer comparison does not name one exact operation",
                                            );
                                        }
                                        found = Some((
                                            slot,
                                            candidate_machine,
                                            Cow::Borrowed(candidate_op),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    let Some((slot, machine, operation)) = found else {
                        return Err(
                            "Terminal integer comparison does not name one exact operation",
                        );
                    };
                    (slot, machine, operation, None)
                };
                use CompilerPrimitiveIntegerComparisonOperation as Comparison;
                use terminal_psi::OperationKind;
                let (left, right) = match (occurrence.comparison, &operation.kind) {
                    (
                        Comparison::Equal | Comparison::NotEqual,
                        OperationKind::IntegerEqual { left, right },
                    )
                    | (
                        Comparison::Less | Comparison::Greater,
                        OperationKind::IntegerLessThan { left, right },
                    )
                    | (
                        Comparison::LessOrEqual | Comparison::GreaterOrEqual,
                        OperationKind::IntegerLessOrEqual { left, right },
                    ) => (*left, *right),
                    _ => return Err("Terminal integer comparison changed operation kind"),
                };
                let Some(result) = operation.result.scalar() else {
                    return Err("Terminal integer comparison has no scalar result");
                };
                if !matches!(result.scalar_type, ScalarType::BooleanBits(_)) {
                    return Err("Terminal integer comparison changed its result type");
                }
                // Terminal Psi lowers integer `!=` as `IntegerEqual` followed by a
                // single `BooleanNot` of its boolean result, so we verify that exact
                // negation still exists in the machine.
                if occurrence.comparison == Comparison::NotEqual {
                    let negations = match indexed {
                        Some(entry) => entry.boolean_not_count(result.id),
                        None => {
                            if let Some((slab, span)) = module.machine_body(machine_slot) {
                                slab.ops(span)
                                    .iter()
                                    .filter(|op_row| {
                                        op_row.op_tag()
                                            == Some(terminal_psi::machines::body_slab::OpTag::BooleanNot)
                                            && matches!(
                                                op_row.decode_kind(slab),
                                                OperationKind::BooleanNot { operand } if operand == result.id
                                            )
                                    })
                                    .count()
                            } else {
                                machine
                                    .operations()
                                    .filter(|candidate| {
                                        matches!(
                                            candidate.kind,
                                            OperationKind::BooleanNot { operand } if operand == result.id
                                        )
                                    })
                                    .count()
                            }
                        }
                    };
                    if negations != 1 {
                        return Err("Terminal integer comparison changed its authored negation");
                    }
                }
                let scalar_type = occurrence
                    .scalar_type()
                    .ok_or("Terminal integer comparison has a noninteger selected type")?;
                for operand in [left, right] {
                    let matched = match indexed {
                        Some(entry) => {
                            unique_scalar_type(&entry.scalars, operand) == Some(scalar_type)
                        }
                        None => {
                            let scalars = sorted_scalar_declarations(module, machine_slot, machine);
                            unique_scalar_type(&scalars, operand) == Some(scalar_type)
                        }
                    };
                    if !matched {
                        return Err("Terminal integer comparison changed operand type or identity");
                    }
                }
            }
            Ok(())
        };
        let workers = worker_budget::current_workers().max(1);
        if workers <= 1 || occurrences.len() < 64 {
            validate_chunk(occurrences)?;
        } else {
            use worker_budget::prelude::*;
            let chunk_size = occurrences.len().div_ceil(workers).max(1);
            let outcomes = occurrences
                .par_chunks(chunk_size)
                .map(validate_chunk)
                .collect_vec();
            for outcome in outcomes {
                outcome?;
            }
        }
        Ok(())
    }
}

type OccurrenceKey = (
    semantic_vocabulary::MachineId,
    semantic_vocabulary::OperationId,
);

// Tracks unique `(MachineId, OperationId)` pairs without allocating hash
// buckets as long as keys arrive in strictly increasing order; lazily upgrades
// to a power-of-two linear-probing table on the first out-of-order key.
struct FlatUniqueOccurrenceSet {
    entries: Vec<OccurrenceKey>,
    buckets: Vec<usize>, // Empty while strictly monotonic; otherwise power-of-two indices into `entries` or `Self::EMPTY`.
}

impl FlatUniqueOccurrenceSet {
    const EMPTY: usize = usize::MAX;

    fn with_capacity(expected_len: usize) -> Self {
        Self {
            entries: Vec::with_capacity(expected_len),
            buckets: Vec::new(),
        }
    }

    fn hash_key(key: OccurrenceKey) -> usize {
        let mut mixed = key.0.get().wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ key.1.get().wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0x94d0_49bb_1331_11eb);
        (mixed ^ (mixed >> 27)) as usize
    }

    fn rebuild_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.next_power_of_two().max(16);
        let mask = bucket_count - 1;
        self.buckets.clear();
        self.buckets.resize(bucket_count, Self::EMPTY);
        for (entry_index, &entry) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_key(entry) & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn insert(&mut self, item: OccurrenceKey) -> bool {
        if self.buckets.is_empty() {
            match self.entries.last() {
                None => {
                    self.entries.push(item);
                    return true;
                }
                Some(&last) if last < item => {
                    self.entries.push(item);
                    return true;
                }
                Some(&last) if last == item => return false,
                Some(_) => {
                    let target_buckets = self
                        .entries
                        .capacity()
                        .max(self.entries.len() + 1)
                        .saturating_mul(2);
                    self.rebuild_buckets(target_buckets);
                }
            }
        } else if (self.entries.len() + 1).saturating_mul(2) > self.buckets.len() {
            self.rebuild_buckets(self.buckets.len().saturating_mul(2));
        }

        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_key(item) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == Self::EMPTY {
                let entry_index = self.entries.len();
                self.entries.push(item);
                self.buckets[slot] = entry_index;
                return true;
            }
            if self.entries[existing_index] == item {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

struct DenseExecutionScope<'a> {
    sorted: &'a [semantic_vocabulary::MachineId],
    dense: Vec<bool>,
}

impl<'a> DenseExecutionScope<'a> {
    fn new(execution_machines: &'a [semantic_vocabulary::MachineId]) -> Self {
        let bound = execution_machines
            .len()
            .saturating_mul(4)
            .saturating_add(64);
        let max_in_bound = execution_machines
            .iter()
            .filter_map(|machine| usize::try_from(machine.get()).ok())
            .filter(|&raw| raw < bound)
            .max()
            .map_or(0, |max_id| max_id + 1);
        let mut dense = vec![false; max_in_bound];
        for &machine in execution_machines {
            if let Ok(raw) = usize::try_from(machine.get())
                && raw < dense.len()
            {
                dense[raw] = true;
            }
        }
        Self {
            sorted: execution_machines,
            dense,
        }
    }

    #[inline]
    fn contains(&self, machine: semantic_vocabulary::MachineId) -> bool {
        if let Ok(raw) = usize::try_from(machine.get())
            && let Some(&present) = self.dense.get(raw)
        {
            return present;
        }
        self.sorted.binary_search(&machine).is_ok()
    }
}

// Fast-path direct lookup when `execution_machines` is dense and 0-based;
// falls back to binary search on the strictly sorted slice otherwise.
fn lookup_execution_machine(
    execution_machines: &[semantic_vocabulary::MachineId],
    machine: semantic_vocabulary::MachineId,
) -> Option<usize> {
    let direct_index = machine.get() as usize;
    if execution_machines.get(direct_index) == Some(&machine) {
        return Some(direct_index);
    }
    execution_machines.binary_search(&machine).ok()
}

fn plan_digest_at(
    plans: &[build_providers::plans::ProviderPlan],
    plan_digests: Option<&[semantic_vocabulary::provider_identity::ProviderPlanDigest]>,
    computed_digests: &mut [Option<semantic_vocabulary::provider_identity::ProviderPlanDigest>],
    index: usize,
) -> Option<semantic_vocabulary::provider_identity::ProviderPlanDigest> {
    if let Some(digests) = plan_digests
        && digests.len() == plans.len()
    {
        return digests.get(index).copied();
    }
    let plan = plans.get(index)?;
    Some(*computed_digests[index].get_or_insert_with(|| plan.identity_digest()))
}

fn sorted_scalar_declarations(
    module: &terminal_psi::TerminalModule,
    machine_slot: usize,
    machine: &terminal_psi::TerminalMachine,
) -> Vec<(semantic_vocabulary::ValueId, ScalarType)> {
    let mut scalars: Vec<(semantic_vocabulary::ValueId, ScalarType)> = machine
        .parameters
        .iter()
        .map(|declaration| (declaration.id, declaration.scalar_type))
        .collect();
    if let Some((slab, span)) = module.machine_body(machine_slot) {
        for position in 0..slab.blocks(span).len() {
            for parameter in slab.block_fields(span, position).parameters {
                scalars.push((parameter.id, parameter.scalar_type));
            }
        }
        for op_row in slab.ops(span) {
            if let terminal_psi::machines::body_slab::ResultFields::Scalar(result) =
                op_row.header(slab).result
            {
                scalars.push((result.id, result.scalar_type));
            }
        }
    } else {
        scalars.extend(
            machine
                .block_parameters()
                .copied()
                .chain(
                    machine
                        .operations()
                        .filter_map(|operation| operation.result.scalar()),
                )
                .map(|declaration| (declaration.id, declaration.scalar_type)),
        );
    }
    if scalars.len() > 1 && !scalars.is_sorted_by_key(|(id, _)| *id) {
        scalars.sort_unstable_by_key(|(id, _)| *id);
    }
    scalars
}

fn unique_scalar_type(
    scalars: &[(semantic_vocabulary::ValueId, ScalarType)],
    operand: semantic_vocabulary::ValueId,
) -> Option<ScalarType> {
    let first = scalars.partition_point(|(id, _)| *id < operand);
    let &(id, scalar_type) = scalars.get(first)?;
    if id != operand
        || scalars
            .get(first + 1)
            .is_some_and(|(next, _)| *next == operand)
    {
        return None;
    }
    Some(scalar_type)
}

// Per-machine sorted lookup tables cached across consecutive occurrences in
// the same machine so we avoid rescanning blocks for every comparison.
struct IndexedComparisonMachine<'a> {
    machine_ptr: *const terminal_psi::TerminalMachine, // Identity key for cache invalidation across iterations.
    operations: Vec<(
        semantic_vocabulary::OperationId,
        Cow<'a, terminal_psi::Operation>,
    )>, // Sorted by `OperationId`.
    scalars: Vec<(semantic_vocabulary::ValueId, ScalarType)>, // Sorted by `ValueId`; duplicates are rejected by `unique_scalar_type`.
    boolean_nots: Vec<semantic_vocabulary::ValueId>, // Sorted operand IDs of every `BooleanNot` in the machine.
}

impl<'a> IndexedComparisonMachine<'a> {
    fn new(
        module: &'a terminal_psi::TerminalModule,
        machine_slot: usize,
        machine: &'a terminal_psi::TerminalMachine,
    ) -> Self {
        let mut operations = Vec::new();
        let mut boolean_nots = Vec::new();
        let mut scalars: Vec<(semantic_vocabulary::ValueId, ScalarType)> = machine
            .parameters
            .iter()
            .map(|declaration| (declaration.id, declaration.scalar_type))
            .collect();
        if let Some((slab, span)) = module.machine_body(machine_slot) {
            for position in 0..slab.blocks(span).len() {
                for parameter in slab.block_fields(span, position).parameters {
                    scalars.push((parameter.id, parameter.scalar_type));
                }
            }
            for op_row in slab.ops(span) {
                let operation = op_row.decode_operation(slab);
                if let Some(result) = operation.result.scalar() {
                    scalars.push((result.id, result.scalar_type));
                }
                if let terminal_psi::OperationKind::BooleanNot { operand } = operation.kind {
                    boolean_nots.push(operand);
                }
                operations.push((operation.id, Cow::Owned(operation)));
            }
        } else {
            for block in &machine.blocks {
                for parameter in &block.parameters {
                    scalars.push((parameter.id, parameter.scalar_type));
                }
                for operation in &block.operations {
                    operations.push((operation.id, Cow::Borrowed(operation)));
                    if let Some(result) = operation.result.scalar() {
                        scalars.push((result.id, result.scalar_type));
                    }
                    if let terminal_psi::OperationKind::BooleanNot { operand } = operation.kind {
                        boolean_nots.push(operand);
                    }
                }
            }
        }
        if operations.len() > 1 && !operations.is_sorted_by_key(|(id, _)| *id) {
            operations.sort_unstable_by_key(|(id, _)| *id);
        }
        if boolean_nots.len() > 1 && !boolean_nots.is_sorted() {
            boolean_nots.sort_unstable();
        }
        if scalars.len() > 1 && !scalars.is_sorted_by_key(|(id, _)| *id) {
            scalars.sort_unstable_by_key(|(id, _)| *id);
        }
        Self {
            machine_ptr: machine as *const terminal_psi::TerminalMachine,
            operations,
            scalars,
            boolean_nots,
        }
    }

    fn unique_operation(
        &self,
        operation_id: semantic_vocabulary::OperationId,
    ) -> Option<&terminal_psi::Operation> {
        let first = self
            .operations
            .partition_point(|(id, _)| *id < operation_id);
        let (id, operation) = self.operations.get(first)?;
        if *id != operation_id
            || self
                .operations
                .get(first + 1)
                .is_some_and(|(next, _)| *next == operation_id)
        {
            return None;
        }
        Some(operation.as_ref())
    }

    fn boolean_not_count(&self, operand: semantic_vocabulary::ValueId) -> usize {
        let first = self.boolean_nots.partition_point(|id| *id < operand);
        self.boolean_nots[first..]
            .iter()
            .take_while(|id| **id == operand)
            .count()
    }
}

// Module declarations need not follow scope order. Track each selected ID
// once so repeated module IDs cannot hide an unknown selected machine.
pub(super) fn validate_comparison_scope(
    module: &terminal_psi::TerminalModule,
    execution_machines: &[semantic_vocabulary::MachineId],
) -> Result<(), &'static str> {
    let invalid_scope = "comparison scope has repeated, unordered or unknown machines";
    if execution_machines.windows(2).any(|rows| rows[0] >= rows[1]) {
        return Err(invalid_scope);
    }
    let mut remaining = execution_machines.len();
    if remaining == 0 {
        return Ok(());
    }
    if remaining <= 256 {
        let mut matched = [0u64; 4];
        for machine in &module.machines {
            if let Some(position) = lookup_execution_machine(execution_machines, machine.id) {
                let bit = 1u64 << (position & 63);
                let word = &mut matched[position >> 6];
                if (*word & bit) == 0 {
                    *word |= bit;
                    remaining -= 1;
                    if remaining == 0 {
                        return Ok(());
                    }
                }
            }
        }
        return Err(invalid_scope);
    }
    let mut matched = vec![0u64; remaining.div_ceil(64)];
    for machine in &module.machines {
        if let Some(position) = lookup_execution_machine(execution_machines, machine.id) {
            let bit = 1u64 << (position & 63);
            let word = &mut matched[position >> 6];
            if (*word & bit) == 0 {
                *word |= bit;
                remaining -= 1;
                if remaining == 0 {
                    return Ok(());
                }
            }
        }
    }
    Err(invalid_scope)
}

#[cfg(test)]
mod comparison_tests;
