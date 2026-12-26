// This module owns call-site matching and validation across Terminal Psi:
// dependent array extents and nominal tail-call correspondences live here,
// while specialized call families sit in submodules (`call_composition` for
// byte/slice views, `callable_refinement` for contract implication goals,
// `closed_conformances` and `closed_reach` for static specialization and
// callback bounds, `evidence_calls` for runtime proof witnesses,
// `owned_activation` for park/resume/lease boundaries, `layout_target` and
// `program_launcher` for sealed/hosted boundaries, `erased_aggregates` and
// `invocation_inputs` for proof-only inputs, and `operational_dependencies`
// for effect separation).
//
// For dependent structural arguments (`const_array_argument_matches` and
// `nominal_call_type_matches`), we walk pairs of `(actual, expected)`
// `StructuralTypeId`s in a worklist, checking that the call's scalar actuals
// establish every `ArrayExtent::Parameter` on the callee and, for nominal
// applications, that record/sum fields, cases, and `requires` clauses still
// agree after substituting the callee's const value IDs and rebinding field
// paths into the actual type's namespace. Even when `actual == expected`, we
// still descend into children because a recursive call can forward a different
// scalar to the same const parameter `N`.
//
// `SeenStructuralTypes` and `VisitedTypePairSet` avoid heap allocation on the
// common small graphs: `SeenStructuralTypes` covers IDs `< 256` in a 4-word
// inline bitset before allocating an open-addressed overflow table, and
// `VisitedTypePairSet` scans a flat `Vec` linearly up to 16 pairs before
// building an open-addressed `u32` slot index.

// Scope boundary: this module checks type, extent, and requirement matching
// between a call site and its callee; it does not check borrow custody,
// liveness, or storage availability, which remain in the descriptor and
// lowered-form checker stages.

pub(crate) mod call_composition;
pub mod closed_conformances;
pub mod closed_reach;
pub(crate) mod erased_aggregates;
#[path = "calls/evidence_calls/evidence_calls.rs"]
pub mod evidence_calls;
pub(crate) mod invocation_inputs;
pub mod layout_target;
pub mod operational_dependencies;
#[path = "calls/owned_activation/owned_activation.rs"]
pub mod owned_activation;
pub mod program_launcher;

/// Whether one call's scalar actuals establish the exact extent indices of
/// its structural actual. Parameter identities stay local to each machine;
/// the invocation supplies the only substitution between them.
pub fn const_array_argument_matches(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    callee: &terminal_psi::TerminalMachine,
    arguments: &[semantic_vocabulary::ValueId],
    actual: semantic_vocabulary::StructuralTypeId,
    expected: semantic_vocabulary::StructuralTypeId,
) -> bool {
    dependent_argument_matches(
        module, caller, callee, arguments, actual, expected, None, None, false,
    )
}

/// Whether `from` reaches `to` through validated folded nominal tail calls in
/// `machine`. Each step checks the jump's actual scalar arguments against the
/// callee's nominal correspondence.
pub(crate) fn folded_nominal_types_match(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    from: semantic_vocabulary::StructuralTypeId,
    to: semantic_vocabulary::StructuralTypeId,
) -> bool {
    use terminal_psi::{CallSite, Terminator};

    if from == to {
        return true;
    }
    if nominal_calls.is_empty() {
        return false;
    }
    let mut formations = Vec::new();
    for formation in &machine.call_formations {
        let (CallSite::Edge(edge), Some(callee_id)) = (formation.site, formation.tail_callee)
        else {
            continue;
        };
        let Some(callee) = module.machine(callee_id) else {
            continue;
        };
        formations.push((edge, callee));
    }
    if formations.is_empty() {
        return false;
    }
    if !formations.windows(2).all(|pair| pair[0].0 <= pair[1].0) {
        formations.sort_unstable_by_key(|(edge, _)| *edge);
    }
    let mut matched = vec![false; formations.len()];
    let mut folded_edges = Vec::with_capacity(formations.len());
    for block in &machine.blocks {
        let Terminator::Jump {
            edge: jump_edge,
            arguments,
            ..
        } = &block.terminator
        else {
            continue;
        };
        let start = formations.partition_point(|(edge, _)| *edge < *jump_edge);
        let end = formations.partition_point(|(edge, _)| *edge <= *jump_edge);
        for index in start..end {
            if !matched[index] {
                matched[index] = true;
                let (edge, callee) = formations[index];
                folded_edges.push((edge, callee, arguments.as_slice()));
            }
        }
    }
    if folded_edges.is_empty() {
        return false;
    }
    if folded_edges.len() > 1
        && folded_edges
            .windows(2)
            .any(|pair| (pair[0].0, pair[0].1.id) >= (pair[1].0, pair[1].1.id))
    {
        folded_edges.sort_by_key(|(edge, callee, _)| (*edge, callee.id));
        folded_edges.dedup_by_key(|(edge, callee, _)| (*edge, callee.id));
    }
    let mut caller_rows = Vec::new();
    for row in nominal_calls {
        if row.caller != machine.id {
            continue;
        }
        let CallSite::Edge(edge) = row.site else {
            continue;
        };
        let Ok(edge_idx) = folded_edges
            .binary_search_by_key(&(edge, row.callee), |(candidate, callee, _)| {
                (*candidate, callee.id)
            })
        else {
            continue;
        };
        let (_, callee, arguments) = folded_edges[edge_idx];
        caller_rows.push((row, callee, arguments));
    }
    if caller_rows.is_empty() {
        return false;
    }
    let mut visited = SeenStructuralTypes::default();
    visited.insert(from);
    let mut pending = vec![from];
    while let Some(current) = pending.pop() {
        for &(row, callee, arguments) in &caller_rows {
            if row.actual != current {
                continue;
            }
            if !nominal_call_type_matches(module, machine, callee, arguments, row) {
                continue;
            }
            if row.expected == to {
                return true;
            }
            if visited.insert(row.expected) {
                pending.push(row.expected);
            }
        }
    }
    false
}

#[derive(Default)]
struct SeenStructuralTypes {
    low_words: [u64; 4], // Inline 256-bit set for dense IDs `< 256`; avoids heap allocation on small modules.
    overflow_keys: Option<std::sync::Arc<[u64]>>, // Power-of-two open-addressed table; `0` is the empty sentinel because `StructuralTypeId` is non-zero.
    overflow_occupied: usize, // Count of non-zero entries in `overflow_keys`; grows at > 75% load (`(n + 1) * 4 > slots * 3`).
}

impl SeenStructuralTypes {
    const INITIAL_OVERFLOW_SLOTS: usize = 16;

    #[inline]
    fn mix_id(raw_id: u64) -> usize {
        let mut mixed = raw_id.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)) as usize
    }

    #[cold]
    fn grow_overflow(&mut self) {
        let next_slots = self
            .overflow_keys
            .as_ref()
            .map_or(Self::INITIAL_OVERFLOW_SLOTS, |slots| slots.len() * 2);
        let mask = next_slots - 1;
        let mut next_keys = vec![0u64; next_slots];
        if let Some(previous) = &self.overflow_keys {
            for &existing in previous.iter() {
                if existing == 0 {
                    continue;
                }
                let mut slot_index = Self::mix_id(existing) & mask;
                while next_keys[slot_index] != 0 {
                    slot_index = (slot_index + 1) & mask;
                }
                next_keys[slot_index] = existing;
            }
        }
        self.overflow_keys = Some(std::sync::Arc::from(next_keys));
    }

    #[inline]
    fn insert(&mut self, type_id: semantic_vocabulary::StructuralTypeId) -> bool {
        let raw_id = type_id.get();
        if raw_id < 256 {
            let word_index = (raw_id >> 6) as usize;
            let bit_mask = 1u64 << (raw_id & 63);
            let word = &mut self.low_words[word_index];
            if (*word & bit_mask) != 0 {
                return false;
            }
            *word |= bit_mask;
            return true;
        }
        let current_slots = self.overflow_keys.as_ref().map_or(0, |slots| slots.len());
        if (self.overflow_occupied + 1) * 4 > current_slots * 3 {
            self.grow_overflow();
        }
        let slots = std::sync::Arc::get_mut(
            self.overflow_keys
                .as_mut()
                .expect("overflow slots initialized"),
        )
        .expect("SeenStructuralTypes overflow_keys uniquely owned");
        let mask = slots.len() - 1;
        let mut slot_index = Self::mix_id(raw_id) & mask;
        loop {
            let existing = slots[slot_index];
            if existing == raw_id {
                return false;
            }
            if existing == 0 {
                slots[slot_index] = raw_id;
                self.overflow_occupied += 1;
                return true;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }
}

/// Open nominal applications at tail calls whose bodies share one frame.
/// Closed Psi has no such correspondence.
#[derive(Clone, Copy)]
pub struct NominalTailCalls<'a> {
    pub module: &'a terminal_psi::TerminalModule,
    pub caller: &'a terminal_psi::TerminalMachine,
    pub rows: &'a [terminal_psi::generic_calls::NominalCallType],
}

impl NominalTailCalls<'_> {
    pub(crate) fn argument_matches(
        self,
        terminator: &terminal_psi::Terminator,
        actual: semantic_vocabulary::StructuralTypeId,
        argument: &terminal_psi::StructuralArgument,
        formal: &terminal_psi::StructuralParameterDeclaration,
    ) -> bool {
        use terminal_psi::generic_calls::CallTypePosition;
        use terminal_psi::{CallSite, Terminator};
        let Terminator::Jump {
            edge,
            arguments,
            structural_arguments,
            ..
        } = terminator
        else {
            return false;
        };
        let position = formal.position;
        let site = CallSite::Edge(*edge);
        let key = (self.caller.id, site, CallTypePosition::Parameter(position));
        let Ok(index) = self.rows.binary_search_by_key(&key, |row| row.key()) else {
            return false;
        };
        let row = &self.rows[index];
        let Some(callee) = self.module.machine(row.callee) else {
            return false;
        };
        row.actual == actual
            && row.expected == formal.structural_type
            && argument.access == formal.access
            && structural_arguments.get(position as usize) == Some(argument)
            && callee
                .structural_parameters
                .get(position as usize)
                .is_some_and(|declared| {
                    declared.structural_type == formal.structural_type
                        && declared.access == formal.access
                        && declared.multiplicity == formal.multiplicity
                        && declared.qualifications == formal.qualifications
                        && declared.projected_qualifications == formal.projected_qualifications
                        && declared.additional_input_qualifications
                            == formal.additional_input_qualifications
                })
            && self
                .caller
                .call_formations
                .iter()
                .any(|formation| formation.site == site && formation.tail_callee == Some(callee.id))
            && nominal_call_type_matches(self.module, self.caller, callee, arguments, row)
    }
}

/// A checked source correspondence supplies nominal equality; the lowered
/// representation still supplies and checks access, fields and array geometry.
pub fn nominal_call_type_matches(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    callee: &terminal_psi::TerminalMachine,
    arguments: &[semantic_vocabulary::ValueId],
    row: &terminal_psi::generic_calls::NominalCallType,
) -> bool {
    if row.caller != caller.id
        || row.callee != callee.id
        || row.actual_application.is_absent()
        || row.expected_application.is_absent()
        || (!row.same_family_transport && row.actual_application != row.expected_application)
        || row.declaration.is_absent()
        || row.const_arguments.is_empty()
    {
        return false;
    }
    let constructor = |mut ty| {
        let mut remaining = module.types.structural_types.len();
        while remaining > 0 {
            remaining -= 1;
            let declaration = module.structural_type(ty)?;
            if !declaration.declaration_identity.is_absent()
                && !matches!(
                    declaration.shape,
                    terminal_psi::StructuralTypeShape::TypeParameter
                )
            {
                return Some(ty);
            }
            ty = match declaration.shape {
                terminal_psi::StructuralTypeShape::Reference {
                    referent: child, ..
                }
                | terminal_psi::StructuralTypeShape::ElementView { element: child, .. }
                | terminal_psi::StructuralTypeShape::FixedArray { element: child, .. } => child,
                _ => return None,
            };
        }
        None
    };
    if constructor(row.actual) != Some(row.actual_constructor)
        || constructor(row.expected) != Some(row.expected_constructor)
        || !module
            .identities
            .text(row.actual_application)
            .is_some_and(|text| !text.is_empty())
    {
        return false;
    }
    for constructor in [row.actual_constructor, row.expected_constructor] {
        if !module
            .structural_type(constructor)
            .is_some_and(|ty| ty.declaration_identity == row.declaration)
        {
            return false;
        }
    }
    let expressions = crate::descriptor_results::TerminalScalarExpressions::new(caller);
    let mut previous = None;
    for binding in &row.const_arguments {
        if previous.is_some_and(|previous| previous >= binding.parameter) {
            return false;
        }
        previous = Some(binding.parameter);
        let Some(actual) = arguments.get(binding.parameter as usize) else {
            return false;
        };
        let Some(formal) = callee.parameters.get(binding.parameter as usize) else {
            return false;
        };
        if formal.scalar_type != binding.actual.scalar_type()
            || expressions.expression(*actual).as_ref() != Some(&binding.actual)
        {
            return false;
        }
    }
    let formal_access = match row.position {
        terminal_psi::generic_calls::CallTypePosition::Parameter(position) => callee
            .structural_parameters
            .get(position as usize)
            .map(|formal| formal.access),
        terminal_psi::generic_calls::CallTypePosition::Result => None,
    };
    dependent_argument_matches(
        module,
        caller,
        callee,
        arguments,
        row.actual,
        row.expected,
        Some(&row.const_arguments),
        formal_access,
        row.same_family_transport,
    )
}

fn folded_parameter_extent_matches(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    owner: semantic_vocabulary::MachineId,
    owner_value: semantic_vocabulary::ValueId,
    actual_value: semantic_vocabulary::ValueId,
) -> bool {
    use terminal_psi::{CallSite, Terminator};

    let Some(owner_machine) = module.machine(owner) else {
        return false;
    };
    let Some(position) = owner_machine
        .parameters
        .iter()
        .position(|formal| formal.id == owner_value)
    else {
        return false;
    };
    let mut head_target = None;
    for formation in &caller.call_formations {
        if formation.tail_callee != Some(owner) {
            continue;
        }
        let CallSite::Edge(edge) = formation.site else {
            return false;
        };
        let mut targets = caller
            .blocks
            .iter()
            .filter_map(|block| match &block.terminator {
                Terminator::Jump {
                    edge: jump_edge,
                    target,
                    ..
                } if *jump_edge == edge => Some(*target),
                _ => None,
            });
        let Some(target) = targets.next() else {
            return false;
        };
        if targets.next().is_some() {
            return false;
        }
        match head_target {
            None => head_target = Some(target),
            Some(existing) if existing != target => return false,
            Some(_) => {}
        }
    }
    let Some(target) = head_target else {
        return false;
    };
    let Some(head) = caller.block(&target) else {
        return false;
    };
    if head.parameters.len() != owner_machine.parameters.len() {
        return false;
    }
    let frame_param = &head.parameters[position];
    if frame_param.scalar_type != owner_machine.parameters[position].scalar_type {
        return false;
    }
    if frame_param.id == actual_value {
        return true;
    }
    // `lower.rs` forwards invariant SCC const inputs as the frame owner's
    // entry value. Accept `actual_value` only when every incoming jump to the
    // folded member's head passes that exact value (or forwards the head's own
    // parameter) at `position`.
    let mut saw_actual = false;
    for block in &caller.blocks {
        for arguments in block.terminator.scalar_arguments_to(target) {
            let Some(&passed) = arguments.get(position) else {
                return false;
            };
            if passed == actual_value {
                saw_actual = true;
            } else if passed != frame_param.id {
                return false;
            }
        }
    }
    saw_actual
}

const VISITED_TYPE_PAIR_INLINE_LIMIT: usize = 16;
const EMPTY_VISITED_TYPE_PAIR_SLOT: u32 = u32::MAX;

#[inline]
fn type_pair_hash(
    actual: semantic_vocabulary::StructuralTypeId,
    expected: semantic_vocabulary::StructuralTypeId,
) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one((actual.get(), expected.get()))
}

#[derive(Default)]
struct VisitedTypePairSet {
    rows: Vec<(
        semantic_vocabulary::StructuralTypeId,
        semantic_vocabulary::StructuralTypeId,
    )>, // Insertion-ordered pairs; scanned linearly until `rows.len() > VISITED_TYPE_PAIR_INLINE_LIMIT`.
    slots: Option<std::sync::Arc<[u32]>>, // Power-of-two open-addressed index into `rows`; `EMPTY_VISITED_TYPE_PAIR_SLOT` marks empty slots and grows at >= 50% load.
}

impl VisitedTypePairSet {
    fn encode_slot(row_position: usize) -> u32 {
        u32::try_from(row_position)
            .ok()
            .filter(|&slot| slot != EMPTY_VISITED_TYPE_PAIR_SLOT)
            .expect("VisitedTypePairSet row index fits in u32 slot")
    }

    fn contains(
        &self,
        pair: (
            semantic_vocabulary::StructuralTypeId,
            semantic_vocabulary::StructuralTypeId,
        ),
    ) -> bool {
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (type_pair_hash(pair.0, pair.1) as usize) & mask;
            while slots[slot_position] != EMPTY_VISITED_TYPE_PAIR_SLOT {
                let row_position = slots[slot_position] as usize;
                if self.rows[row_position] == pair {
                    return true;
                }
                slot_position = (slot_position + 1) & mask;
            }
            false
        } else {
            self.rows.contains(&pair)
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_VISITED_TYPE_PAIR_SLOT; slot_count];
        let mask = slot_count - 1;
        for (row_position, &(actual, expected)) in self.rows.iter().enumerate() {
            let mut slot_position = (type_pair_hash(actual, expected) as usize) & mask;
            while slots[slot_position] != EMPTY_VISITED_TYPE_PAIR_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Self::encode_slot(row_position);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }

    fn insert(
        &mut self,
        pair: (
            semantic_vocabulary::StructuralTypeId,
            semantic_vocabulary::StructuralTypeId,
        ),
    ) -> bool {
        if self.contains(pair) {
            return false;
        }
        let row_position = self.rows.len();
        self.rows.push(pair);
        if let Some(slots) = &mut self.slots {
            if self.rows.len() * 2 >= slots.len() {
                let next_slot_count = slots.len() * 2;
                self.rebuild_slots(next_slot_count);
                return true;
            }
            let slots =
                std::sync::Arc::get_mut(slots).expect("VisitedTypePairSet slots uniquely owned");
            let mask = slots.len() - 1;
            let mut slot_position = (type_pair_hash(pair.0, pair.1) as usize) & mask;
            while slots[slot_position] != EMPTY_VISITED_TYPE_PAIR_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Self::encode_slot(row_position);
        } else if self.rows.len() > VISITED_TYPE_PAIR_INLINE_LIMIT {
            let initial_slot_count = (self.rows.len() * 2).next_power_of_two().max(64);
            self.rebuild_slots(initial_slot_count);
        }
        true
    }
}

fn dependent_argument_matches(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    callee: &terminal_psi::TerminalMachine,
    arguments: &[semantic_vocabulary::ValueId],
    actual: semantic_vocabulary::StructuralTypeId,
    expected: semantic_vocabulary::StructuralTypeId,
    const_arguments: Option<&[terminal_psi::generic_calls::NominalConstArgument]>,
    formal_access: Option<terminal_psi::StructuralAccess>,
    same_family_transport: bool,
) -> bool {
    use terminal_psi::{ArrayExtent, StructuralTypeShape};
    if arguments.len() != callee.parameters.len() {
        return false;
    }
    let mut pending = vec![(actual, expected)];
    let mut visited = VisitedTypePairSet::default();
    while let Some((actual, expected)) = pending.pop() {
        if !visited.insert((actual, expected)) {
            continue;
        }
        let identical = actual == expected;
        let (Some(actual), Some(expected)) = (
            module.structural_type(actual),
            module.structural_type(expected),
        ) else {
            if identical
                && module
                    .types
                    .structural_referents
                    .iter()
                    .any(|referent| referent.id == expected && referent.abstract_opaque)
            {
                continue;
            }
            return false;
        };
        // Equal local types still contain invocation-dependent equations in
        // a recursive call. Inspect their selected children before accepting
        // identity; a caller may forward a different scalar to the same N.
        if identical {
            pending.extend(expected.quotient_carrier.map(|child| (child, child)));
            if let Some(restriction) = &expected.scalar_restriction {
                pending.extend(restriction.as_structural().map(|child| (child, child)));
            }
        }
        if identical && !matches!(expected.shape, StructuralTypeShape::FixedArray { .. }) {
            match &expected.shape {
                StructuralTypeShape::Reference { referent, .. }
                | StructuralTypeShape::ElementView {
                    element: referent, ..
                } => {
                    pending.push((*referent, *referent));
                }
                shape => {
                    for (_, field) in shape.fields_with_case() {
                        pending.extend(field.inline_carrier.map(|child| (child, child)));
                        pending
                            .extend(field.field_type.as_structural().map(|child| (child, child)));
                    }
                }
            }
            continue;
        }
        if !identical
            && (actual.declaration_identity != expected.declaration_identity
                || actual.owns_linear_claim != expected.owns_linear_claim
                || actual.multiplicity != expected.multiplicity
                || actual.no_code_affine_cleanup != expected.no_code_affine_cleanup
                || actual.descriptor_cleanup != expected.descriptor_cleanup
                || actual.nominal_cleanup.is_some()
                || expected.nominal_cleanup.is_some()
                || actual.quotient_carrier.is_some()
                || expected.quotient_carrier.is_some()
                || actual.scalar_restriction.is_some()
                || expected.scalar_restriction.is_some()
                || if same_family_transport {
                    actual.requires.len() != expected.requires.len()
                } else {
                    !dependent_requirements_match(module, actual, expected, callee, const_arguments)
                })
        {
            return false;
        }
        if const_arguments.is_some() {
            let children = match (&actual.shape, &expected.shape) {
                (
                    StructuralTypeShape::Reference {
                        referent: left,
                        access: la,
                    },
                    StructuralTypeShape::Reference {
                        referent: right,
                        access: ra,
                    },
                ) if la == ra => Some((*left, *right)),
                (
                    StructuralTypeShape::ElementView {
                        element: left,
                        access: la,
                    },
                    StructuralTypeShape::ElementView {
                        element: right,
                        access: ra,
                    },
                ) if la == ra
                    || match formal_access {
                        Some(terminal_psi::StructuralAccess::MutableBorrow) => {
                            *la == Some(terminal_psi::StructuralAccess::MutableBorrow)
                                && ra.is_none()
                        }
                        Some(terminal_psi::StructuralAccess::SharedBorrow) => {
                            (matches!(
                                la,
                                None | Some(terminal_psi::StructuralAccess::MutableBorrow)
                            ) && *ra == Some(terminal_psi::StructuralAccess::SharedBorrow))
                                || (la.is_none()
                                    && *ra == Some(terminal_psi::StructuralAccess::MutableBorrow))
                        }
                        _ => false,
                    } =>
                {
                    Some((*left, *right))
                }
                _ => None,
            };
            if let Some(children) = children {
                pending.push(children);
                continue;
            }
            let same_shape = match (&actual.shape, &expected.shape) {
                (
                    StructuralTypeShape::Record { storage: left, .. },
                    StructuralTypeShape::Record { storage: right, .. },
                ) => left == right,
                (
                    StructuralTypeShape::TargetSum { storage: left, .. },
                    StructuralTypeShape::TargetSum { storage: right, .. },
                ) => left == right,
                (StructuralTypeShape::Sum { .. }, StructuralTypeShape::Sum { .. })
                | (StructuralTypeShape::Mixed { .. }, StructuralTypeShape::Mixed { .. }) => true,
                _ => false,
            };
            if same_shape {
                if actual.declaration_identity.is_absent()
                    || actual.shape.cases().len() != expected.shape.cases().len()
                    || actual.shape.cases().iter().zip(expected.shape.cases()).any(
                        |(left, right)| {
                            left.identity != right.identity
                                || left.declaration_identity != right.declaration_identity
                                || left.fields.len() != right.fields.len()
                        },
                    )
                {
                    return false;
                }
                let mut left = actual.shape.fields();
                let mut right = expected.shape.fields();
                loop {
                    match (left.next(), right.next()) {
                        (None, None) => break,
                        (Some(left), Some(right)) => {
                            if left.identity != right.identity
                                || left.declaration_identity != right.declaration_identity
                                || left.relevance != right.relevance
                                || left.storage != right.storage
                            {
                                return false;
                            }
                            match (&left.field_type, &right.field_type) {
                                (
                                    terminal_psi::StructuralFieldType::Structural(left),
                                    terminal_psi::StructuralFieldType::Structural(right),
                                ) => pending.push((*left, *right)),
                                (left, right) if left == right => {}
                                _ => return false,
                            }
                            match (left.inline_carrier, right.inline_carrier) {
                                (Some(left), Some(right)) => pending.push((left, right)),
                                (None, None) => {}
                                _ => return false,
                            }
                        }
                        _ => return false,
                    }
                }
                continue;
            }
        }
        let (
            StructuralTypeShape::FixedArray {
                element: ae,
                length: al,
            },
            StructuralTypeShape::FixedArray {
                element: ee,
                length: el,
            },
        ) = (&actual.shape, &expected.shape)
        else {
            return false;
        };
        let length = if let ArrayExtent::Parameter { owner, value } = el {
            if *owner != callee.id {
                return false;
            }
            let Some(position) = callee
                .parameters
                .iter()
                .position(|formal| formal.id == *value)
            else {
                return false;
            };
            let Some(actual_value) = arguments.get(position) else {
                return false;
            };
            match al {
                ArrayExtent::Parameter { owner, value } => {
                    (*owner == caller.id && value == actual_value)
                        || (const_arguments.is_some()
                            && folded_parameter_extent_matches(
                                module,
                                caller,
                                *owner,
                                *value,
                                *actual_value,
                            ))
                }
                ArrayExtent::Literal(length) => {
                    crate::constant_runtime_index(caller, *actual_value) == Some(*length)
                }
                ArrayExtent::Application(_) => false,
            }
        } else {
            al == el
        };
        if !length {
            return false;
        }
        pending.push((*ae, *ee));
    }
    true
}

fn dependent_requirements_match(
    module: &terminal_psi::TerminalModule,
    actual: &terminal_psi::StructuralTypeDeclaration,
    expected: &terminal_psi::StructuralTypeDeclaration,
    callee: &terminal_psi::TerminalMachine,
    const_arguments: Option<&[terminal_psi::generic_calls::NominalConstArgument]>,
) -> bool {
    let Some(const_arguments) = const_arguments else {
        return actual.requires == expected.requires;
    };
    if actual.requires.len() != expected.requires.len() {
        return false;
    }
    // Record clauses retain their owning machine's const value IDs. Compare
    // the callee's clauses after binding those IDs to the checked actuals.
    let substitute = |value| {
        const_arguments.iter().find_map(|argument| {
            let formal = callee.parameters.get(argument.parameter as usize)?;
            (formal.id == value).then_some(&argument.actual)
        })
    };
    let actual_type = actual.id;
    let expected_type = expected.id;
    actual
        .requires
        .iter()
        .zip(&expected.requires)
        .all(|(actual, expected)| {
            let mut bound = true;
            let complete = expected.visit_value_ids(|value| bound &= substitute(value).is_some());
            if !bound {
                return false;
            }
            let mut expected = expected.clone();
            if !complete
                && !rebind_requirements_paths(&mut expected, &|path| {
                    corresponding_record_path(module, actual_type, expected_type, path)
                })
            {
                return false;
            }
            crate::substitution::substitute_proposition_values_with(&expected, &substitute)
                .is_ok_and(|mapped| *actual == mapped)
        })
}

fn corresponding_record_path(
    module: &terminal_psi::TerminalModule,
    actual: semantic_vocabulary::StructuralTypeId,
    expected: semantic_vocabulary::StructuralTypeId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
) -> Option<Vec<semantic_vocabulary::CanonicalStructuralPathSegment>> {
    use crate::exactly_one::exactly_one;
    use semantic_vocabulary::CanonicalStructuralPathSegment;

    // A case selects a field namespace inside its sum. It does not
    // select another structural type until its payload field is chosen.
    fn field_owner(
        prefix: &[CanonicalStructuralPathSegment],
    ) -> (
        &[CanonicalStructuralPathSegment],
        Option<semantic_vocabulary::StructuralCaseId>,
    ) {
        match prefix.split_last() {
            Some((CanonicalStructuralPathSegment::Case(case), parent)) => (parent, Some(*case)),
            _ => (prefix, None),
        }
    }

    let types = module.types.structural_types.iter();
    let mut translated = Vec::with_capacity(path.len());
    for (position, step) in path.iter().enumerate() {
        let (from, source_case) = field_owner(&path[..position]);
        let (to, destination_case) = field_owner(&translated);
        if source_case.is_some() && !matches!(step, CanonicalStructuralPathSegment::Field(_)) {
            return None;
        }
        let source = crate::canonical_structural_path_tip(types.clone(), expected, from)?;
        let destination = crate::canonical_structural_path_tip(types.clone(), actual, to)?;
        let step = match *step {
            CanonicalStructuralPathSegment::Field(id) => {
                let (_, field) = exactly_one(source.shape.fields_with_case(), |(case, field)| {
                    case.map(|case| case.id) == source_case && field.id == id
                })?;
                let (_, corresponding) =
                    exactly_one(destination.shape.fields_with_case(), |(case, candidate)| {
                        case.map(|case| case.id) == destination_case
                            && candidate.identity == field.identity
                            && candidate.declaration_identity == field.declaration_identity
                    })?;
                CanonicalStructuralPathSegment::Field(corresponding.id)
            }
            CanonicalStructuralPathSegment::Case(id) => {
                let case = exactly_one(source.shape.cases().iter(), |case| case.id == id)?;
                let corresponding = exactly_one(destination.shape.cases().iter(), |candidate| {
                    candidate.identity == case.identity
                        && candidate.declaration_identity == case.declaration_identity
                })?;
                CanonicalStructuralPathSegment::Case(corresponding.id)
            }
            step => step,
        };
        translated.push(step);
    }
    Some(translated)
}

fn rebind_requirements_paths(
    clause: &mut semantic_vocabulary::Proposition,
    path: &impl Fn(
        &[semantic_vocabulary::CanonicalStructuralPathSegment],
    ) -> Option<Vec<semantic_vocabulary::CanonicalStructuralPathSegment>>,
) -> bool {
    use semantic_vocabulary::{IntegerMathTerm, Proposition, ScalarTerm};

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
            Proposition::Conjunction(clauses_to_visit)
            | Proposition::Disjunction(clauses_to_visit) => clauses.extend(clauses_to_visit),
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                clauses.extend([premise.as_mut(), conclusion.as_mut()]);
            }
            Proposition::StructuralCaseMembership { subject, case } => {
                if subject.root().get() != 1 {
                    return false;
                }
                let mut selection = subject.path().to_vec();
                selection.push(semantic_vocabulary::CanonicalStructuralPathSegment::Case(
                    *case,
                ));
                let Some(mut rebound) = path(&selection) else {
                    return false;
                };
                let Some(semantic_vocabulary::CanonicalStructuralPathSegment::Case(selected)) =
                    rebound.pop()
                else {
                    return false;
                };
                *subject = semantic_vocabulary::StructuralCaseSubject::new(subject.root(), rebound);
                *case = selected;
            }
            Proposition::Truth | Proposition::Falsehood => {}
            _ => return false,
        }
    }
    while let Some(term) = math.pop() {
        if let IntegerMathTerm::Embed(scalar) = term {
            terms.push(scalar.as_mut());
        } else {
            term.append_operands_mut(&mut math);
        }
    }
    while let Some(term) = terms.pop() {
        match term {
            semantic_vocabulary::scalar_term_predicate_quint_pattern!(path: current, root, ..) => {
                if root.get() != 1 {
                    return false;
                }
                let Some(rebound) = path(current) else {
                    return false;
                };
                *current = rebound;
            }
            ScalarTerm::StructuralRead { .. } => return false,
            _ => term.append_operands_mut(&mut terms),
        }
    }
    true
}

pub mod callable_refinement;

#[cfg(test)]
mod visited_type_pair_set_tests {
    use super::{SeenStructuralTypes, VisitedTypePairSet};
    use semantic_vocabulary::StructuralTypeId;

    #[test]
    fn visited_type_pair_set_promotes_past_inline_threshold() {
        let mut visited = VisitedTypePairSet::default();
        for raw_id in (1u64..=32u64).rev() {
            let a = StructuralTypeId::new(raw_id).unwrap();
            let b = StructuralTypeId::new(raw_id + 100).unwrap();
            assert!(visited.insert((a, b)));
            assert!(!visited.insert((a, b)));
        }
        assert!(visited.slots.is_some());
        for raw_id in 1u64..=32u64 {
            let a = StructuralTypeId::new(raw_id).unwrap();
            let b = StructuralTypeId::new(raw_id + 100).unwrap();
            assert!(!visited.insert((a, b)));
            assert!(visited.insert((b, a)));
        }
    }

    #[test]
    fn seen_structural_types_handles_inline_bitset_and_overflow_growth() {
        let mut seen = SeenStructuralTypes::default();
        for raw_id in [1u64, 63, 64, 255] {
            let id = StructuralTypeId::new(raw_id).unwrap();
            assert!(seen.insert(id));
            assert!(!seen.insert(id));
        }
        assert!(seen.overflow_keys.is_none());
        for offset in (0..32u64).rev() {
            let id = StructuralTypeId::new(256 + offset * 5).unwrap();
            assert!(seen.insert(id));
            assert!(!seen.insert(id));
        }
        assert!(seen.overflow_keys.is_some());
        for offset in 0..32u64 {
            let id = StructuralTypeId::new(256 + offset * 5).unwrap();
            assert!(!seen.insert(id));
        }
    }

    #[test]
    fn dependent_argument_matches_target_sum_only_with_matching_storage() {
        use semantic_vocabulary::{
            ContractId, IntegerSign, IntegerType, MachineId, ScalarType, StructuralCaseId,
            StructuralFieldId,
        };
        use terminal_psi::{
            BindingRelevance, LayoutApplicationId, MachineContract, RegisterTargetApplicability,
            StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
            StructuralMultiplicity, StructuralSumStorage, StructuralTypeDeclaration,
            StructuralTypeShape, TerminalIdentityIndex, TerminalMachine, TerminalModule,
        };

        let mut module = TerminalModule::declarations();
        let make_target_sum = |id: u64, app: u32| StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(10),
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(app)),
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: TerminalIdentityIndex(20),
                    inline_carrier: None,
                    id: StructuralFieldId::new(id * 10 + 1).unwrap(),
                    identity: TerminalIdentityIndex(21),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                    )),
                    storage: None,
                }],
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: TerminalIdentityIndex(30),
                    id: StructuralCaseId::new(id * 10 + 2).unwrap(),
                    identity: TerminalIdentityIndex(31),
                    fields: Vec::new(),
                }],
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };
        module.types.structural_types.push(make_target_sum(1, 1));
        module.types.structural_types.push(make_target_sum(2, 1));
        module.types.structural_types.push(make_target_sum(3, 2));

        let machine = TerminalMachine {
            id: MachineId::new(1).unwrap(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            call_formations: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: semantic_vocabulary::BlockId::new(1).unwrap(),
            blocks: Vec::new(),
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        };
        assert!(super::dependent_argument_matches(
            &module,
            &machine,
            &machine,
            &[],
            StructuralTypeId::new(1).unwrap(),
            StructuralTypeId::new(2).unwrap(),
            Some(&[]),
            None,
            false,
        ));
        assert!(!super::dependent_argument_matches(
            &module,
            &machine,
            &machine,
            &[],
            StructuralTypeId::new(1).unwrap(),
            StructuralTypeId::new(3).unwrap(),
            Some(&[]),
            None,
            false,
        ));
    }
}
