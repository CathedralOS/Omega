// Support helpers for `host::bindings` that authenticate a lent mutable
// `TestGroup` storage root before recording a provider selection or group
// configuration against the registration that issued it.

use super::*;
use terminal_interpreter::{
    TerminalOriginalScalarBackings, TerminalOriginalStorageRequest, TerminalOriginalStorageRoot,
};

const ISSUED_GROUP: &str =
    "provider selection requires a TestGroup issued by this Build activation";

impl TerminalBuildBindingHost {
    pub(super) fn original_test_group(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        requests: &[TerminalOriginalStorageRequest],
    ) -> Result<
        (
            usize,
            TerminalOriginalStorageRoot,
            TerminalOriginalScalarBackings,
        ),
        TerminalEffectRejection,
    > {
        let refuse = || TerminalEffectRejection::new(ISSUED_GROUP);
        let [request] = requests else {
            return Err(refuse());
        };
        let shape = self.group_shape.as_ref().ok_or_else(refuse)?;
        if request.root().artifact() != self.artifact.semantic()
            || request.argument_index() != 0
            || request.access() != terminal_psi::StructuralAccess::MutableBorrow
            || !request.argument_path().is_empty()
            || !request.referent().is_empty()
            || !(shape.referent() == request.view_type()
                && self
                    .group_requests
                    .iter()
                    .any(|call| call.site.boundary == boundary)
                || self.calls.iter().any(|call| {
                    call.site.boundary == boundary
                        && matches!(call.operand,
                            Some(TerminalBuildBindingOperand::TestGroup { referent }) if referent == request.view_type())
                }))
        {
            return Err(refuse());
        }
        let fields = request.values();
        // Require strictly sorted field paths so `lookup_sorted_by` can binary-search safely.
        if !fields
            .windows(2)
            .all(|pair| pair[0].path() < pair[1].path())
        {
            return Err(refuse());
        }
        let disabled_path = shape.disabled_path();
        let disabled = lookup_sorted_by(fields, |field| field.path().cmp(&disabled_path))
            .ok_or_else(refuse)?;
        let disabled_backing = fields[disabled].backing().ok_or_else(refuse)?;
        let state = lock_state(&self.state).map_err(TerminalEffectRejection::new)?;
        // Match the live scalar backing cell by storage identity so a guest-copied
        // `TestGroup` record can never impersonate an issued registration.
        let group = state
            .executed
            .iter()
            .position(|selection| {
                matches!(selection, ActivationSelection::TestGroup(group) if group.owns_settings(disabled_backing.as_ref()))
            })
            .ok_or_else(refuse)?;
        drop(state);
        let backings = fields
            .iter()
            .map(|field| field.backing().cloned().ok_or_else(refuse))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((group, request.root(), vec![backings]))
    }
}

impl TerminalBuildBindingAdapter {
    pub(super) fn take_presented_group(
        &mut self,
        storage: &[terminal_interpreter::TerminalBoundaryStorageBuffer],
    ) -> Result<usize, TerminalEffectRejection> {
        let (root, group) = self
            .presented_group
            .take()
            .ok_or_else(|| TerminalEffectRejection::new(ISSUED_GROUP))?;
        let [terminal_interpreter::TerminalBoundaryStorageBuffer::Structural(buffer)] = storage
        else {
            return Err(TerminalEffectRejection::new(ISSUED_GROUP));
        };
        if buffer
            .original_storage()
            .is_none_or(|loan| loan.root() != root)
        {
            return Err(TerminalEffectRejection::new(ISSUED_GROUP));
        }
        Ok(group)
    }
}

impl BindingState {
    pub(super) fn record_group_provider(
        &mut self,
        group: usize,
        selection: ExecutedProductSelection,
    ) -> Result<(), TerminalEffectRejection> {
        let Some(ActivationSelection::TestGroup(registration)) = self.executed.get_mut(group)
        else {
            return Err(TerminalEffectRejection::new(ISSUED_GROUP));
        };
        registration.select_provider(selection)
    }
}

// Check the first and last elements before binary-searching the interior so
// small or endpoint-heavy field lists avoid extra comparisons.
fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}
