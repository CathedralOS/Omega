//! Availability of scalar observations supplied only to proofs.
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

pub(super) fn sources(machine: &TerminalMachine) -> std::collections::BTreeMap<PlaceId, bool> {
    let mut tracked = std::collections::BTreeMap::new();
    let mut add = |terms: &[ScalarTerm]| {
        tracked.extend(observations(terms).map(|(root, _)| (root, false)));
    };
    for block in &machine.blocks {
        for op in &block.operations {
            if let Some(terms) = op
                .kind
                .module_invocation()
                .map(|call| call.erased_arguments)
                .or_else(|| {
                    op.kind
                        .callable_invocation()
                        .map(|call| call.erased_arguments)
                })
            {
                add(terms);
            }
        }
        match &block.terminator {
            terminal_psi::Terminator::InvokeNoNormal {
                erased_arguments, ..
            }
            | terminal_psi::Terminator::Jump {
                erased_arguments, ..
            } => add(erased_arguments),
            terminal_psi::Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                add(&when_true.erased_arguments);
                add(&when_false.erased_arguments);
            }
            _ => {}
        }
    }
    tracked
}

/// A value silently retired by runtime last-use analysis can still supply a
/// proof. An explicit move, destructor, or ended descriptor grants no such fact.
pub(super) fn retire(
    sources: &mut std::collections::BTreeMap<PlaceId, bool>,
    place: PlaceId,
    region: &Region,
    types: &[StructuralTypeDeclaration],
    declared: semantic_vocabulary::StructuralTypeId,
) {
    if let Some(available) = sources.get_mut(&place) {
        *available = region.available(&[])
            && !region.initializing_at(&[])
            && !terminal_psi::structural_type_has_borrowed_storage_by(
                |id| types.iter().find(|row| row.id == id),
                declared,
            );
    }
}

impl Analysis<'_> {
    pub(super) fn erased_observations(
        &mut self,
        state: &State,
        arguments: &[ScalarTerm],
        site: Site,
    ) -> Result<(), Error> {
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
                self.types.iter(),
                root.structural_type,
                parent,
            )
            .ok_or_else(|| {
                Error::malformed("erased observation has no declared storage path").at(site)
            })?;
            let (region, _) = self
                .observed_field(place, &path, field)
                .map_err(|e| e.at(site))?;
            if state.regions[index(place.get())?].is_none()
                && state.erased_sources.get(&place) == Some(&true)
            {
                continue;
            }
            self.read(state, place, &region, site)?;
        }
        Ok(())
    }
}
