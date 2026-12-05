//! Availability of scalar observations supplied only to proofs.
use super::*;
use semantic_vocabulary::{ContentPlaceVersion, ScalarTerm};

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(super) struct Source {
    pub(super) retired: bool,
    pub(super) lender: Option<PlaceId>,
}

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

pub(super) fn sources(machine: &TerminalMachine) -> std::collections::BTreeMap<PlaceId, Source> {
    let mut tracked = std::collections::BTreeMap::new();
    let mut add = |terms: &[ScalarTerm]| {
        tracked.extend(observations(terms).map(|(root, _)| (root, Source::default())));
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
    // A shared descriptor formed directly over a whole place, and never
    // used by another runtime operation, cannot be retargeted. Preserve
    // the exact lender as an additional availability check at proof uses.
    if tracked.is_empty() {
        return tracked;
    }
    let mut candidates: std::collections::BTreeMap<_, _> = machine
        .operations()
        .filter_map(|op| {
            let place = op.result.as_structural()?.place;
            match &op.kind {
                terminal_psi::OperationKind::EstablishReference {
                    source,
                    storage: None,
                } if tracked.contains_key(&place)
                    && source.access == StructuralAccess::SharedBorrow
                    && source.path.is_empty() =>
                {
                    Some((place, source.place))
                }
                _ => None,
            }
        })
        .collect();
    if !candidates.is_empty() {
        for block in &machine.blocks {
            for op in &block.operations {
                for (usage, _) in op.kind.storage_uses() {
                    if let Some(root) = crate::storage::storage_use_root(usage) {
                        candidates.remove(&root);
                    }
                }
            }
            for usage in block.terminator.execution_storage_uses() {
                candidates.remove(&usage.root);
            }
        }
        for (place, lender) in candidates {
            tracked.entry(place).or_default().lender = Some(lender);
            tracked.entry(lender).or_default();
        }
    }
    tracked
}

/// A value silently retired by runtime last-use analysis can still supply a
/// proof. A shared descriptor also requires its unchanged lender at each use.
pub(super) fn retire(
    sources: &mut std::collections::BTreeMap<PlaceId, Source>,
    place: PlaceId,
    region: &Region,
    types: &[StructuralTypeDeclaration],
    declared: semantic_vocabulary::StructuralTypeId,
) {
    if let Some(source) = sources.get_mut(&place) {
        source.retired = region.available(&[])
            && !region.initializing_at(&[])
            && (source.lender.is_some()
                || !terminal_psi::structural_type_has_borrowed_storage_by(
                    |id| types.iter().find(|row| row.id == id),
                    declared,
                ));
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
            self.erased_read(state, place, path, site)?;
            if let [Segment::Referent, tail @ ..] = path
                && let Some(lender) = state
                    .erased_sources
                    .get(&place)
                    .and_then(|source| source.lender)
            {
                self.erased_read(state, lender, tail, site)?;
            }
        }
        Ok(())
    }

    fn erased_read(
        &mut self,
        state: &State,
        place: PlaceId,
        path: &[Segment],
        site: Site,
    ) -> Result<(), Error> {
        let Some(root) = self.root(place)? else {
            return Ok(());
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
            && state
                .erased_sources
                .get(&place)
                .is_some_and(|source| source.retired)
        {
            return Ok(());
        }
        self.read(state, place, &region, site)
    }
}
