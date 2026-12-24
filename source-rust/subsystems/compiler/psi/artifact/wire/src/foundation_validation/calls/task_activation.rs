// Validates recorded task-activation storage demands, frame identity hashes, suspension
// monotonicity across call edges, and live-carry crossings.

use crate::codec_error::{CodecError, malformed};
use arena::{DirectProbeTable, EpochMarks};
use terminal_psi::*;

pub(crate) fn validate(module: &TerminalModule) -> Result<(), CodecError> {
    let demands = &module.execution.task_activation_demands;
    if demands.is_empty() {
        return Ok(());
    }
    let identity = |index| {
        if !module
            .identities
            .text(index)
            .is_some_and(|text| !text.is_empty())
        {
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
    let mut owned_preparations = DirectProbeTable::<u64, ()>::new();
    let mut frames: Vec<(u64, bool)> = Vec::new();
    // Every marked state has already resolved in this identity table.
    let mut states = EpochMarks::new(module.identities.entries().len());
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
                if owned_preparations
                    .insert(selection.preparation.get(), ())
                    .is_some()
                {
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
            // @Volatile: Domain byte `0x57` and `finish_or(1)` must match the producer's
            // task-activation frame identity hash.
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
            states.clear();
            for state in &frame.states {
                identity(state.state)?;
                if !states.mark(state.state.0) {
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
            if !states.is_marked(frame.entry.0) {
                return malformed("task activation frame omits its entry state");
            }
            for call in &frame.calls {
                let Some(callee_may_suspend) = lookup_frame_may_suspend(&frames, call.callee)
                else {
                    return malformed("task activation call has no callee frame");
                };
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
                if !states.is_marked(call.state.0) {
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

fn lookup_frame_may_suspend<K: Copy + Ord>(frames: &[(K, bool)], target: K) -> Option<bool> {
    let (&(first_key, first_flag), rest) = frames.split_first()?;
    match target.cmp(&first_key) {
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Equal => return Some(first_flag),
        std::cmp::Ordering::Greater => {}
    }
    let (&(last_key, last_flag), middle) = rest.split_last()?;
    match target.cmp(&last_key) {
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Equal => return Some(last_flag),
        std::cmp::Ordering::Less => {}
    }
    middle
        .binary_search_by_key(&target, |&(id, _)| id)
        .ok()
        .map(|offset| middle[offset].1)
}
