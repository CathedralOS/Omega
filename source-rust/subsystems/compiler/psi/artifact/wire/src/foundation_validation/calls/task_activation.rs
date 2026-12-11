//! Validate the storage, frames and suspension crossings of recorded task activations.
use crate::codec_error::{CodecError, malformed};
use terminal_psi::*;

const DENSE_ID_LIMIT: usize = 65_536;

#[derive(Default)]
struct DenseU64Set {
    dense: Vec<bool>,
    sparse: Vec<u64>,
}

impl DenseU64Set {
    fn insert(&mut self, raw: u64) -> bool {
        if raw < DENSE_ID_LIMIT as u64 {
            let index = raw as usize;
            if index >= self.dense.len() {
                self.dense.resize(index + 1, false);
            }
            if self.dense[index] {
                return false;
            }
            self.dense[index] = true;
            true
        } else if self.sparse.last().is_some_and(|&last| last < raw) {
            self.sparse.push(raw);
            true
        } else {
            match self.sparse.binary_search(&raw) {
                Ok(_) => false,
                Err(slot) => {
                    self.sparse.insert(slot, raw);
                    true
                }
            }
        }
    }
}

#[derive(Default)]
struct GenerationStateSet {
    marks: Vec<u32>,
    generation: u32,
    sparse: Vec<u32>,
}

impl GenerationStateSet {
    fn reset(&mut self) {
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.marks.fill(0);
            self.generation = 1;
        }
        self.sparse.clear();
    }

    fn insert(&mut self, state: TerminalIdentityIndex) -> bool {
        let index = state.0 as usize;
        if index < DENSE_ID_LIMIT {
            if index >= self.marks.len() {
                self.marks.resize(index + 1, 0);
            }
            if self.marks[index] == self.generation {
                return false;
            }
            self.marks[index] = self.generation;
            true
        } else if self.sparse.last().is_some_and(|&last| last < state.0) {
            self.sparse.push(state.0);
            true
        } else {
            match self.sparse.binary_search(&state.0) {
                Ok(_) => false,
                Err(slot) => {
                    self.sparse.insert(slot, state.0);
                    true
                }
            }
        }
    }

    fn contains(&self, state: TerminalIdentityIndex) -> bool {
        let index = state.0 as usize;
        if index < DENSE_ID_LIMIT {
            self.marks
                .get(index)
                .is_some_and(|&mark| mark == self.generation)
        } else {
            self.sparse.binary_search(&state.0).is_ok()
        }
    }
}

pub(crate) fn validate(module: &TerminalModule) -> Result<(), CodecError> {
    let demands = &module.execution.task_activation_demands;
    if demands.is_empty() {
        return Ok(());
    }
    let identity = |index| {
        if module.identities.text(index).is_none_or(str::is_empty) {
            malformed("task activation has an unresolved identity")
        } else {
            Ok(())
        }
    };
    let value = |value_type| match value_type {
        TerminalTaskValueType::Unit | TerminalTaskValueType::Scalar(_) => Ok(()),
        TerminalTaskValueType::Structural(id) if module.structural_type(id).is_some() => Ok(()),
        _ => malformed("task activation value has no storage declaration"),
    };
    let resident = |row: &TerminalTaskResidentValue| {
        identity(row.normalized_identity)?;
        value(row.value_type)
    };
    let mut owned_preparations = DenseU64Set::default();
    let mut frames: Vec<(u64, bool)> = Vec::new();
    let mut states = GenerationStateSet::default();
    let mut coordinates = Vec::new();
    let mut places = Vec::new();
    for demand in demands {
        match &demand.origin {
            TerminalActivationOrigin::TaskRuntime(runtime) => {
                for index in [
                    runtime.requirement_callable_identity,
                    runtime.requirement_owner_path,
                    runtime.authored_requirement_identity,
                ] {
                    identity(index)?;
                }
            }
            TerminalActivationOrigin::Caller(selection) => {
                if !owned_preparations.insert(selection.preparation.get() - 1) {
                    return malformed("one prepare application has more than one activation plan");
                }
                // The caller reserves backing from this report. Checking just its
                // signature would allow an image to omit a live value at a park.
                let required =
                    terminal_semantics::calls::owned_activation::caller_demand(module, *selection)
                        .map_err(CodecError::MalformedStructuralFoundation)?;
                if *demand != required {
                    return malformed(
                        "prepared activation storage demand differs from its selected worker",
                    );
                }
            }
        }
        identity(demand.machine_callable_identity)?;
        identity(demand.entry)?;
        if demand.report_fingerprint == 0
            || demand.entry_report_fingerprint == 0
            || demand.contract_report_fingerprint == 0
            || demand.specialization_report_fingerprint == 0
            || demand.specialization_commitment == [0; 32]
        {
            return malformed("task activation has an absent commitment");
        }
        for argument in demand
            .signature_arguments
            .iter()
            .chain([&demand.signature_outcome])
        {
            identity(argument.normalized_identity)?;
            value(argument.value_type)?;
        }
        frames.clear();
        frames.extend(
            demand
                .frames
                .iter()
                .map(|frame| (frame.identity, frame.may_suspend)),
        );
        frames.sort_unstable_by_key(|&(id, _)| id);
        if frames.first().is_some_and(|&(id, _)| id == 0)
            || frames.windows(2).any(|pair| pair[0].0 == pair[1].0)
        {
            return malformed("task activation frame roster repeats an identity");
        }
        let root = demand
            .frames
            .iter()
            .find(|frame| frame.identity == demand.root_frame)
            .ok_or(CodecError::MalformedStructuralFoundation(
                "task activation root frame is absent",
            ))?;
        if root.machine_callable_identity != demand.machine_callable_identity
            || root.entry != demand.entry
            || root.may_suspend != demand.may_suspend
        {
            return malformed("task activation root frame differs from its selected entry");
        }
        for frame in &demand.frames {
            identity(frame.machine_callable_identity)?;
            identity(frame.entry)?;
            let mut hash = wire::fnv1a::Fnv1a::new();
            hash.byte(0x57);
            hash.string_terminated(
                module
                    .identities
                    .text(frame.machine_callable_identity)
                    .unwrap_or_default(),
            );
            hash.string_terminated(module.identities.text(frame.entry).unwrap_or_default());
            if frame.identity != hash.finish_or(1) {
                return malformed(
                    "task activation frame identity differs from its callable and entry",
                );
            }
            if frame.states.is_empty() {
                return malformed("task activation frame has no resident states");
            }
            states.reset();
            for state in &frame.states {
                identity(state.state)?;
                if !states.insert(state.state) {
                    return malformed("task activation frame repeats a state");
                }
                for row in state
                    .resident
                    .iter()
                    .chain(state.crossing_arguments.iter().flatten())
                {
                    resident(row)?;
                }
            }
            if !states.contains(frame.entry) {
                return malformed("task activation frame omits its entry state");
            }
            for call in &frame.calls {
                let Ok(slot) = frames.binary_search_by_key(&call.callee, |&(id, _)| id) else {
                    return malformed("task activation call has no callee frame");
                };
                let callee_may_suspend = frames[slot].1;
                if !frame.may_suspend && callee_may_suspend {
                    return malformed(
                        "non-suspending task activation frame cannot call a suspending frame",
                    );
                }
            }
            coordinates.clear();
            let mut coords_strictly_inc = true;
            let mut prev_coord = None;
            for call in &frame.unresolved_calls {
                if !states.contains(call.state) {
                    return malformed(
                        "task activation unresolved call has no unique state coordinate",
                    );
                }
                let coord = (call.state, call.statement_index, call.call_ordinal);
                if let Some(prev) = prev_coord {
                    if coord == prev {
                        return malformed(
                            "task activation unresolved call has no unique state coordinate",
                        );
                    }
                    if coord < prev {
                        coords_strictly_inc = false;
                    }
                }
                prev_coord = Some(coord);
                coordinates.push(coord);
            }
            if !coords_strictly_inc {
                coordinates.sort_unstable();
                if coordinates.windows(2).any(|pair| pair[0] == pair[1]) {
                    return malformed(
                        "task activation unresolved call has no unique state coordinate",
                    );
                }
            }
        }
        for crossing in &demand.crossings {
            if crossing.identity == 0 {
                return malformed("task activation has a zero crossing identity");
            }
            places.clear();
            let mut places_strictly_inc = true;
            let mut prev_place = None;
            for live in &crossing.live_carry {
                if live.place == 0 || live.value_type == 0 || live.claims.contains(&0) {
                    return malformed("task activation carry has an invalid live identity");
                }
                if let Some(prev) = prev_place {
                    if live.place == prev {
                        return malformed("task activation carry has an invalid live identity");
                    }
                    if live.place < prev {
                        places_strictly_inc = false;
                    }
                }
                prev_place = Some(live.place);
                places.push(live.place);
            }
            if !places_strictly_inc {
                places.sort_unstable();
                if places.windows(2).any(|pair| pair[0] == pair[1]) {
                    return malformed("task activation carry has an invalid live identity");
                }
            }
        }
    }
    Ok(())
}
