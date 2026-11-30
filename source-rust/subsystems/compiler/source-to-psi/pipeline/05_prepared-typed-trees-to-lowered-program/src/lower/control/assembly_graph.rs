/*
Lower an inline checked assembly CFG (`asm { ... }`) into ordinary Terminal Psi
blocks, edges, block parameters, and `ScalarBlockInvariant` checks.
*/

use std::collections::{BTreeSet, VecDeque};

use semantic_vocabulary::{BlockId, Proposition, ValueId};
use terminal_check_tables::Checked;
use terminal_check_tables::values::ValueOrigin;

use super::super::places::Bound;
use super::super::{Lowering, Reached};
use crate::SourceOrigin;
use crate::body::{AssemblyGraphBlock, AssemblyGraphExit, Expression, ExpressionKind, Statement};
use crate::canonical;

impl Lowering<'_> {
    pub(super) fn lower_assembly_graph(
        &mut self,
        scratch_slots: &[usize],
        scalar_clause_slots: &[usize],
        structural_clause_slots: &[usize],
        blocks: &[AssemblyGraphBlock],
        source: SourceOrigin,
    ) -> Checked<Reached<()>> {
        let count = blocks.len();
        if count == 0 {
            return Ok(Reached::Value(()));
        }

        // 1. Reachability from block 0 and predecessor sets.
        let mut reachable = vec![false; count];
        let mut predecessors = vec![Vec::<usize>::new(); count];
        let mut exit_reachable = false;
        let mut queue = VecDeque::new();
        reachable[0] = true;
        queue.push_back(0);
        while let Some(index) = queue.pop_front() {
            let mut visit_edge = |target: Option<usize>| match target {
                Some(next) => {
                    if !predecessors[next].contains(&index) {
                        predecessors[next].push(index);
                    }
                    if !reachable[next] {
                        reachable[next] = true;
                        queue.push_back(next);
                    }
                }
                None => exit_reachable = true,
            };
            let fallthrough = (index + 1 < count).then_some(index + 1);
            match blocks[index].exit {
                AssemblyGraphExit::Fallthrough => visit_edge(fallthrough),
                AssemblyGraphExit::Jump(target) => visit_edge(Some(target)),
                AssemblyGraphExit::ZeroFlag { target, .. } => {
                    visit_edge(Some(target));
                    visit_edge(fallthrough);
                }
            }
        }

        // 2. Must-initialization dataflow for scratch slots across reachable blocks.
        let scratch_set: BTreeSet<usize> = scratch_slots.iter().copied().collect();
        let mut block_gen = vec![BTreeSet::<usize>::new(); count];
        let mut block_kill = vec![BTreeSet::<usize>::new(); count];
        for (index, block) in blocks.iter().enumerate() {
            if !reachable[index] {
                continue;
            }
            for statement in &block.statements {
                match statement {
                    Statement::Bind { slot, .. } if scratch_set.contains(slot) => {
                        block_gen[index].insert(*slot);
                        block_kill[index].remove(slot);
                    }
                    Statement::AssemblyRegister { slot } if scratch_set.contains(slot) => {
                        block_kill[index].insert(*slot);
                        block_gen[index].remove(slot);
                    }
                    _ => {}
                }
            }
        }
        let mut in_init = vec![BTreeSet::<usize>::new(); count];
        let mut out_init = vec![BTreeSet::<usize>::new(); count];
        for index in 1..count {
            if reachable[index] {
                in_init[index] = scratch_set.clone();
            }
        }
        for index in 0..count {
            if reachable[index] {
                out_init[index] = in_init[index]
                    .difference(&block_kill[index])
                    .copied()
                    .chain(block_gen[index].iter().copied())
                    .collect();
            }
        }
        loop {
            let mut changed = false;
            for index in 1..count {
                if !reachable[index] {
                    continue;
                }
                let mut preds = predecessors[index].iter().copied();
                let mut next_in = match preds.next() {
                    Some(first) => out_init[first].clone(),
                    None => BTreeSet::new(),
                };
                for pred in preds {
                    next_in.retain(|slot| out_init[pred].contains(slot));
                }
                if next_in != in_init[index] {
                    in_init[index] = next_in;
                    out_init[index] = in_init[index]
                        .difference(&block_kill[index])
                        .copied()
                        .chain(block_gen[index].iter().copied())
                        .collect();
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // 3. Collect outer scalar slots written inside any reachable block.
        let entry_slots = self.slots.clone();
        let mut written_outer_scalars = Vec::new();
        for (index, block) in blocks.iter().enumerate() {
            if !reachable[index] {
                continue;
            }
            for statement in &block.statements {
                if let Statement::Bind { slot, .. } = statement
                    && !scratch_set.contains(slot)
                    && matches!(entry_slots.get(*slot), Some(Some(Bound::Scalar(_))))
                    && !written_outer_scalars.contains(slot)
                {
                    written_outer_scalars.push(*slot);
                }
            }
        }

        // 4. Decide block parameter slots and allocate Terminal Psi blocks.
        let mut block_ids = vec![None::<BlockId>; count];
        let mut block_param_slots = vec![Vec::<usize>::new(); count];
        let mut block_params = vec![Vec::<(usize, ValueId)>::new(); count];

        for (index, block) in blocks.iter().enumerate() {
            if !reachable[index] {
                continue;
            }
            let block_id = self.block(block.source);
            block_ids[index] = Some(block_id);

            let mut param_slots = written_outer_scalars.clone();
            for &slot in &in_init[index] {
                if !param_slots.contains(&slot) {
                    param_slots.push(slot);
                }
            }
            if !block.requires.is_empty() {
                let referenced =
                    self.assembly_clause_slots(&block.requires, scalar_clause_slots, block.source)?;
                for &slot in &referenced {
                    if param_slots.contains(&slot) {
                        continue;
                    }
                    if scratch_set.contains(&slot) {
                        return Err(crate::reject(
                            self.id,
                            block.source,
                            "assembly block entry requires an initialized register on its incoming edge",
                        ));
                    }
                    if !self.is_immutable_machine_parameter(&entry_slots, slot) {
                        param_slots.push(slot);
                    }
                }
                // Terminal Psi requires at least one runtime argument on edges
                // entering a block with a `ScalarBlockInvariant`.
                if param_slots.is_empty() {
                    for &slot in &referenced {
                        if !param_slots.contains(&slot) {
                            param_slots.push(slot);
                        }
                    }
                }
            }
            let mut params = Vec::with_capacity(param_slots.len());
            for &slot in &param_slots {
                let value = self.allocate_assembly_block_parameter(block_id, slot, params.len())?;
                params.push((slot, value));
            }
            block_param_slots[index] = param_slots;
            block_params[index] = params;
        }

        let exit_block = exit_reachable.then(|| self.block(source));
        let exit_param_slots = written_outer_scalars.clone();
        let mut exit_params = Vec::with_capacity(exit_param_slots.len());
        if let Some(exit_id) = exit_block {
            for &slot in &exit_param_slots {
                let value =
                    self.allocate_assembly_block_parameter(exit_id, slot, exit_params.len())?;
                exit_params.push((slot, value));
            }
        }

        // 5. Install `ScalarBlockInvariant` on every reachable block with `requires`.
        let structural_places =
            self.assembly_structural_places(&entry_slots, structural_clause_slots);
        for (index, block) in blocks.iter().enumerate() {
            if !reachable[index] || block.requires.is_empty() {
                continue;
            }
            let block_id = block_ids[index].expect("reachable block has an id");
            let predicate = self.substitute_assembly_clauses(
                &block.requires,
                scalar_clause_slots,
                &block_params[index],
                &entry_slots,
                &structural_places,
                block.source,
            )?;
            self.invariants.push(terminal_psi::ScalarBlockInvariant {
                machine: self.id,
                header: block_id,
                predicate,
                arrivals: Vec::new(),
            });
            self.sources.predicate_establishments.push((
                block_id,
                terminal_check_tables::program::EstablishedCondition::AssemblyBlockEntry(
                    block.label.clone(),
                ),
            ));
        }

        // 6. Jump from the enclosing block into block 0.
        let entry_id = block_ids[0].expect("block 0 is reachable");
        let entry_args = self.assembly_edge_arguments(&block_param_slots[0], blocks[0].source)?;
        self.jump(entry_id, entry_args, blocks[0].source)?;

        // 7. Lower each reachable block's statements, ensures, and terminator.
        for (index, block) in blocks.iter().enumerate() {
            if !reachable[index] {
                continue;
            }
            let block_id = block_ids[index].expect("reachable block has an id");
            self.enter(block_id);
            self.slots = entry_slots.clone();
            for &slot in scratch_slots {
                *self.slot_mut(slot)? = Some(Bound::UninitializedRegister);
            }
            for &(slot, param_val) in &block_params[index] {
                if matches!(
                    self.slots.get(slot),
                    Some(Some(Bound::Scalar(_)) | Some(Bound::UninitializedRegister))
                ) {
                    *self.slot_mut(slot)? = Some(Bound::Scalar(param_val));
                }
            }

            let mut ended = false;
            for statement in &block.statements {
                if let Reached::Ended(_) = self.statement(statement)? {
                    ended = true;
                    break;
                }
            }
            if ended {
                continue;
            }

            if !block.ensures.is_empty() {
                let ensures_block = self.block(block.source);
                let referenced =
                    self.assembly_clause_slots(&block.ensures, scalar_clause_slots, block.source)?;
                let mut ensures_param_slots = Vec::new();
                for &slot in &referenced {
                    if !self.is_immutable_machine_parameter(&self.slots, slot)
                        && !ensures_param_slots.contains(&slot)
                    {
                        ensures_param_slots.push(slot);
                    }
                }
                if ensures_param_slots.is_empty() {
                    for &slot in &referenced {
                        if !ensures_param_slots.contains(&slot) {
                            ensures_param_slots.push(slot);
                        }
                    }
                }
                let mut ensures_params = Vec::with_capacity(ensures_param_slots.len());
                for &slot in &ensures_param_slots {
                    let value = self.allocate_assembly_block_parameter(
                        ensures_block,
                        slot,
                        ensures_params.len(),
                    )?;
                    ensures_params.push((slot, value));
                }
                let current_places =
                    self.assembly_structural_places(&self.slots, structural_clause_slots);
                let predicate = self.substitute_assembly_clauses(
                    &block.ensures,
                    scalar_clause_slots,
                    &ensures_params,
                    &self.slots,
                    &current_places,
                    block.source,
                )?;
                self.invariants.push(terminal_psi::ScalarBlockInvariant {
                    machine: self.id,
                    header: ensures_block,
                    predicate,
                    arrivals: Vec::new(),
                });
                self.sources.predicate_establishments.push((
                    ensures_block,
                    terminal_check_tables::program::EstablishedCondition::AssemblyBlockEntry(
                        block.label.clone(),
                    ),
                ));
                let ensures_args =
                    self.assembly_edge_arguments(&ensures_param_slots, block.source)?;
                self.jump(ensures_block, ensures_args, block.source)?;
                self.enter(ensures_block);
            }

            let fallthrough_dest = |idx: usize| -> (BlockId, &[usize]) {
                if idx + 1 < count {
                    (
                        block_ids[idx + 1].expect("fallthrough target is reachable"),
                        &block_param_slots[idx + 1],
                    )
                } else {
                    (
                        exit_block.expect("exit block is reachable"),
                        &exit_param_slots,
                    )
                }
            };

            match block.exit {
                AssemblyGraphExit::Fallthrough => {
                    let (dest, params) = fallthrough_dest(index);
                    let args = self.assembly_edge_arguments(params, block.source)?;
                    self.jump(dest, args, block.source)?;
                }
                AssemblyGraphExit::Jump(target) => {
                    let dest = block_ids[target].expect("jump target is reachable");
                    let args =
                        self.assembly_edge_arguments(&block_param_slots[target], block.source)?;
                    self.jump(dest, args, block.source)?;
                }
                AssemblyGraphExit::ZeroFlag {
                    zf_slot,
                    target,
                    when_set,
                } => {
                    let Some(Bound::Scalar(cond)) = *self.slot_mut(zf_slot)? else {
                        return Err(crate::reject(
                            self.id,
                            block.source,
                            "assembly conditional branch requires an established zero flag",
                        ));
                    };
                    let taken_dest = block_ids[target].expect("branch target is reachable");
                    let taken_args =
                        self.assembly_edge_arguments(&block_param_slots[target], block.source)?;
                    let (fall_dest, fall_params) = fallthrough_dest(index);
                    let fall_args = self.assembly_edge_arguments(fall_params, block.source)?;
                    if when_set {
                        self.branch(
                            cond,
                            (taken_dest, taken_args),
                            (fall_dest, fall_args),
                            block.source,
                        )?;
                    } else {
                        self.branch(
                            cond,
                            (fall_dest, fall_args),
                            (taken_dest, taken_args),
                            block.source,
                        )?;
                    }
                }
            }
        }

        // 8. Resume in the post-assembly continuation block if reachable.
        if let Some(exit_id) = exit_block {
            self.enter(exit_id);
            self.slots = entry_slots;
            for &slot in scratch_slots {
                *self.slot_mut(slot)? = Some(Bound::UninitializedRegister);
            }
            for &(slot, param_val) in &exit_params {
                *self.slot_mut(slot)? = Some(Bound::Scalar(param_val));
            }
            Ok(Reached::Value(()))
        } else {
            Ok(Reached::Ended(source))
        }
    }

    fn is_immutable_machine_parameter(&self, slots: &[Option<Bound>], slot: usize) -> bool {
        let Some(Some(Bound::Scalar(value))) = slots.get(slot) else {
            return false;
        };
        matches!(
            self.tables.values.get(*value).map(|row| row.origin),
            Some(ValueOrigin::MachineParameter { .. })
        )
    }

    fn allocate_assembly_block_parameter(
        &mut self,
        block: BlockId,
        slot: usize,
        index: usize,
    ) -> Checked<ValueId> {
        let value_type = self.slot_type(slot)?;
        let scalar = value_type
            .scalar()
            .ok_or_else(|| self.internal("non-scalar assembly slot"))?;
        let position = self.position(index)?;
        let value = self.value(scalar, ValueOrigin::BlockParameter { block, position });
        self.parameter(block, value, scalar)?;
        self.qualify(value, value_type.qualification())?;
        Ok(value)
    }

    fn assembly_clause_slots(
        &self,
        clauses: &[Proposition],
        scalar_clause_slots: &[usize],
        source: SourceOrigin,
    ) -> Checked<Vec<usize>> {
        let mut referenced = Vec::new();
        for clause in clauses {
            let mut missing = false;
            clause.visit_value_ids(|value| {
                let index = usize::try_from(value.get() - 1).ok();
                if let Some(slot) = index.and_then(|i| scalar_clause_slots.get(i).copied()) {
                    if !referenced.contains(&slot) {
                        referenced.push(slot);
                    }
                } else {
                    missing = true;
                }
            });
            if missing {
                return Err(crate::reject(
                    self.id,
                    source,
                    "assembly block entry requires an initialized register on its incoming edge",
                ));
            }
        }
        Ok(referenced)
    }

    fn assembly_structural_places(
        &self,
        slots: &[Option<Bound>],
        structural_clause_slots: &[usize],
    ) -> Vec<Option<canonical::FormalStorage>> {
        structural_clause_slots
            .iter()
            .map(|&slot| match slots.get(slot) {
                Some(Some(Bound::Record(place) | Bound::Home(place))) => {
                    Some(canonical::FormalStorage::whole(*place))
                }
                _ => None,
            })
            .collect()
    }

    fn substitute_assembly_clauses(
        &self,
        clauses: &[Proposition],
        scalar_clause_slots: &[usize],
        block_params: &[(usize, ValueId)],
        slots: &[Option<Bound>],
        structural_places: &[Option<canonical::FormalStorage>],
        source: SourceOrigin,
    ) -> Checked<Proposition> {
        let placeholder = ValueId::new(1).expect("nonzero value id");
        let mut actuals = vec![placeholder; scalar_clause_slots.len()];
        for (index, &slot) in scalar_clause_slots.iter().enumerate() {
            if let Some((_, param_val)) = block_params.iter().find(|(s, _)| *s == slot) {
                actuals[index] = *param_val;
            } else if let Some(Some(Bound::Scalar(value))) = slots.get(slot)
                && matches!(
                    self.tables.values.get(*value).map(|row| row.origin),
                    Some(ValueOrigin::MachineParameter { .. })
                )
            {
                actuals[index] = *value;
            }
        }
        let mut predicates = Vec::with_capacity(clauses.len());
        for clause in clauses {
            let mut valid = true;
            clause.visit_value_ids(|value| {
                let index = usize::try_from(value.get() - 1).ok();
                let Some(slot) = index.and_then(|i| scalar_clause_slots.get(i).copied()) else {
                    valid = false;
                    return;
                };
                valid &= block_params.iter().any(|(s, _)| *s == slot)
                    || self.is_immutable_machine_parameter(slots, slot);
            });
            if !valid {
                return Err(crate::reject(
                    self.id,
                    source,
                    "assembly block entry requires an initialized register on its incoming edge",
                ));
            }
            predicates.push(canonical::substitute_parameters(
                clause,
                &actuals,
                structural_places,
                &self.tables.values,
                self.id,
            )?);
        }
        canonical::conjunction(predicates, self.id)
    }

    fn assembly_edge_arguments(
        &mut self,
        param_slots: &[usize],
        source: SourceOrigin,
    ) -> Checked<Vec<ValueId>> {
        let mut arguments = Vec::with_capacity(param_slots.len());
        for &slot in param_slots {
            match *self.slot_mut(slot)? {
                Some(Bound::Scalar(value)) => arguments.push(value),
                Some(Bound::Home(_)) => {
                    let expr = Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(slot),
                        result: Some(self.slot_type(slot)?),
                        source,
                    };
                    match self.scalar(&expr)? {
                        Reached::Value(value) => arguments.push(value),
                        Reached::Ended(_) => {
                            return Err(self.internal("loading assembly slot home terminated"));
                        }
                    }
                }
                Some(Bound::UninitializedRegister) => {
                    return Err(crate::reject(
                        self.id,
                        source,
                        "assembly edge carries an uninitialized register",
                    ));
                }
                _ => {
                    return Err(self.internal("assembly edge slot has no scalar binding"));
                }
            }
        }
        Ok(arguments)
    }
}
