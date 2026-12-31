// Tracks availability of proof-only erased scalar field observations so
// silently retired no-code homes can still supply proofs while moved homes cannot.

use super::*;
use semantic_vocabulary::{ContentPlaceVersion, ScalarTerm};

fn observations(terms: &[ScalarTerm]) -> impl Iterator<Item = (PlaceId, &[Segment])> {
    let mut pending: Vec<_> = terms.iter().collect();
    std::iter::from_fn(move || {
        while let Some(term) = pending.pop() {
            match term {
                ScalarTerm::BooleanField {
                    root,
                    path,
                    version: ContentPlaceVersion::Current,
                    ..
                }
                | ScalarTerm::IntegerField {
                    root,
                    path,
                    version: ContentPlaceVersion::Current,
                    ..
                }
                | ScalarTerm::IeeeFloatField {
                    root,
                    path,
                    version: ContentPlaceVersion::Current,
                    ..
                } => return Some((*root, path.as_slice())),
                _ => term.append_operands(&mut pending),
            }
        }
        None
    })
}

pub(super) fn sources_into(
    machine: &TerminalMachine,
    body: BodyView<'_>,
    tracked: &mut Vec<Option<bool>>,
) -> Result<(), Error> {
    use super::body_view::op_tag_can_have_erased_arguments;
    use terminal_psi::machines::body_slab::TermTag;
    tracked.clear();
    let mut add = |terms: &[ScalarTerm]| -> Result<(), Error> {
        if terms.is_empty() {
            return Ok(());
        }
        for (root, _) in observations(terms) {
            let row = index(root.get())?;
            if row >= machine.structural_places.len() {
                return Err(Error::malformed(
                    "erased observation names an undeclared place",
                ));
            }
            if tracked.len() <= row {
                tracked.resize(row + 1, None);
            }
            tracked[row] = Some(false);
        }
        Ok(())
    };
    for block_slot in 0..body.block_count() {
        for op_index in 0..body.block_op_count(block_slot) {
            if let Some((_, row)) = body.slab_op_row(block_slot, op_index) {
                let Some(tag) = row.op_tag() else {
                    return Err(Error::malformed("corrupt wave slab operation tag"));
                };
                if !op_tag_can_have_erased_arguments(tag) {
                    continue;
                }
            }
            let operation = body.op_ref_at(block_slot, op_index)?;
            if let Some(terms) = operation
                .kind
                .module_invocation()
                .map(|call| call.erased_arguments)
                .or_else(|| {
                    operation
                        .kind
                        .callable_invocation()
                        .map(|call| call.erased_arguments)
                })
            {
                add(terms)?;
            }
        }
        if let Some((_, term_row)) = body.slab_term_row(block_slot) {
            let Some(term_tag) = term_row.term_tag() else {
                return Err(Error::malformed("corrupt wave slab terminator tag"));
            };
            if !matches!(
                term_tag,
                TermTag::InvokeNoNormal | TermTag::Jump | TermTag::Conditional
            ) {
                continue;
            }
        }
        let term = body.term_ref_at(block_slot)?;
        match &*term {
            terminal_psi::Terminator::InvokeNoNormal {
                erased_arguments, ..
            }
            | terminal_psi::Terminator::Jump {
                erased_arguments, ..
            } => add(erased_arguments)?,
            terminal_psi::Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                add(&when_true.erased_arguments)?;
                add(&when_false.erased_arguments)?;
            }
            terminal_psi::Terminator::EliminateEmpty { .. }
            | terminal_psi::Terminator::ExternalCompletion { .. }
            | terminal_psi::Terminator::StructuralCase { .. }
            | terminal_psi::Terminator::Return { .. }
            | terminal_psi::Terminator::ReturnUnit { .. }
            | terminal_psi::Terminator::ReturnStructural { .. }
            | terminal_psi::Terminator::Crash { .. }
            | terminal_psi::Terminator::PrivilegeExit { .. } => {}
        }
    }
    Ok(())
}

/// A value silently retired by runtime last-use analysis can still supply a
/// proof. An explicit move, destructor, or ended descriptor grants no such fact.
pub(super) fn retire(
    sources: &mut [Option<bool>],
    row: usize,
    region: RegionHandle,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    declared: semantic_vocabulary::StructuralTypeId,
) {
    if let Some(Some(available)) = sources.get_mut(row) {
        *available = region.is_whole_available() && !types.has_borrowed_storage(declared);
    }
}

impl Analysis<'_> {
    pub(super) fn erased_observations(
        &mut self,
        state: &WorkState,
        arguments: &[ScalarTerm],
        site: Site,
    ) -> Result<(), Error> {
        if arguments.is_empty() {
            return Ok(());
        }
        for (place, path) in observations(arguments) {
            let Some(root) = self.root(place)? else {
                continue;
            };
            // The primitive endpoint may be an inline field without a separate
            // structural type declaration. Resolve its owner and use the ordinary
            // field selector to validate that final projection.
            let (parent, field) = match path.split_last() {
                Some((Segment::Field(field), prefix)) => (prefix, Some(*field)),
                _ => (path, None),
            };
            let path = crate::canonical_structural_storage_path(
                self.type_index,
                root.structural_type,
                parent,
            )
            .ok_or_else(|| {
                Error::malformed("erased observation has no declared storage path").at(site)
            })?;
            let (region, _) = self
                .observed_field(place, &path, field)
                .map_err(|error| error.at(site))?;
            let row = index(place.get())?;
            if state.regions[row].is_none() && state.erased_sources.get(row) == Some(&Some(true)) {
                continue;
            }
            self.read(state, place, &region, site)?;
        }
        Ok(())
    }
}
