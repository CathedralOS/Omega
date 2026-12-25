// Offline structural and cross-table association validation for representation availability, selections, and demands.

use super::PackagePolicyRepresentation;
use crate::record::validation::{ordered, ordered_by};
use crate::record::{PackageReviewNominalIdentity, PackageReviewNominalOwner};

impl PackagePolicyRepresentation {
    pub(crate) fn validate_canonical_structure(&self) -> Result<(), &'static str> {
        self.target.validate_canonical_structure()?;
        ordered(&self.declarations)?;
        for declaration in &self.declarations {
            declaration.validate_resolved()?;
            if declaration.owner != PackageReviewNominalOwner::Package(self.package) {
                return Err("representation declaration has another package owner");
            }
        }
        self.validate_availability()?;
        self.validate_selections()?;
        self.validate_demands()
    }

    fn validate_owned_opaque(
        &self,
        opaque: &PackageReviewNominalIdentity,
    ) -> Result<(), &'static str> {
        opaque.validate_resolved()?;
        if opaque.owner == PackageReviewNominalOwner::Package(self.package)
            && lookup_sorted(&self.declarations, opaque).is_none()
        {
            return Err("representation policy omits its own opaque declaration");
        }
        Ok(())
    }

    fn validate_availability(&self) -> Result<(), &'static str> {
        ordered_by(&self.producer_availability, |left, right| {
            left.conformance.identity.cmp(&right.conformance.identity)
        })?;
        for candidate in &self.producer_availability {
            self.validate_owned_opaque(&candidate.opaque)?;
            candidate.carrier.validate_resolved()?;
            let conformance = &candidate.conformance;
            crate::record::public_policy::validation::validate_conformance_shape(conformance)?;
            conformance.identity.validate_resolved()?;
            conformance.interface.trait_identity.validate_resolved()?;
            if conformance.identity.owner != PackageReviewNominalOwner::Package(self.package)
                || conformance.interface.arguments.len() != 2
                || !conformance.interface.lifetime_arguments.is_empty()
                || !conformance.interface.requirements.is_empty()
            {
                return Err(
                    "representation producer surface has inconsistent ownership or interface",
                );
            }
        }
        Ok(())
    }

    fn validate_selections(&self) -> Result<(), &'static str> {
        ordered_by(&self.selected_availability, |left, right| {
            left.opaque.cmp(&right.opaque)
        })?;
        // Both `selected_availability` and `declarations` are sorted by opaque identity,
        // so advancing `declaration_cursor` keeps local-ownership lookups amortized linear.
        let mut declaration_cursor = 0usize;
        for selection in &self.selected_availability {
            selection.opaque.validate_resolved()?;
            if selection.opaque.owner == PackageReviewNominalOwner::Package(self.package) {
                let Some(offset) =
                    lookup_sorted(&self.declarations[declaration_cursor..], &selection.opaque)
                else {
                    return Err("representation policy omits its own opaque declaration");
                };
                declaration_cursor += offset + 1;
            }
            selection.carrier.validate_resolved()?;
            let application = &selection.application;
            application.declaration.validate_resolved()?;
            application.trait_identity.validate_resolved()?;
            if selection.selection_owner != PackageReviewNominalOwner::Package(self.package)
                || !application.lifetime_arguments.is_empty()
                || !application.trait_lifetime_arguments.is_empty()
                || application.trait_arguments.len() != 2
                || !application.rows.is_empty()
            {
                return Err(
                    "representation selection has an inconsistent owner or closed interface",
                );
            }
            if let Some(producer_index) =
                lookup_sorted_by(&self.producer_availability, |candidate| {
                    candidate.conformance.identity.cmp(&application.declaration)
                })
            {
                let candidate = &self.producer_availability[producer_index];
                if candidate.opaque != selection.opaque
                    || candidate.carrier != selection.carrier
                    || candidate.conformance.interface.trait_identity != application.trait_identity
                    || candidate.conformance.interface.arguments != application.trait_arguments
                {
                    return Err(
                        "representation selection differs from its public producer surface",
                    );
                }
            }
        }
        Ok(())
    }

    fn validate_demands(&self) -> Result<(), &'static str> {
        ordered_by(&self.demands, |left, right| left.compare_application(right))?;
        // Demands are ordered by `(calling_application, opaque)`, so every demand for the same
        // boundary call forms one contiguous slice that must agree on its full `PackagePolicyCallingPlan`
        // and cover `calling.opaque_uses` 1:1 in order.
        let mut remaining = self.demands.as_slice();
        while let Some(first) = remaining.first() {
            let count = 1 + remaining[1..]
                .iter()
                .take_while(|demand| first.compare_calling_application(demand).is_eq())
                .count();
            let group = &remaining[..count];
            let calling = &first.calling;
            calling.validate_canonical_structure()?;
            if calling.target != self.target || group.len() != calling.opaque_uses.len() {
                return Err("representation demand target or complete opaque-use coverage differs");
            }
            let mut selection_cursor = 0usize;
            for (group_index, (demand, use_)) in group.iter().zip(&calling.opaque_uses).enumerate()
            {
                if (group_index > 0 && demand.calling != *calling) || demand.opaque != use_.opaque {
                    return Err(
                        "representation demands disagree on their shared calling application",
                    );
                }
                let offset = lookup_sorted_by(
                    &self.selected_availability[selection_cursor..],
                    |selection| selection.opaque.cmp(&demand.opaque),
                )
                .ok_or("representation demand has no selected availability")?;
                let selection_index = selection_cursor + offset;
                selection_cursor = selection_index + 1;
                let selection = &self.selected_availability[selection_index];
                if use_.carrier != selection.carrier
                    || use_.selection_owner != selection.selection_owner
                    || use_.application != selection.application
                    || use_.origin != selection.origin
                    || use_.lifecycle != selection.lifecycle
                    || use_.copy_disposition != selection.copy_disposition
                {
                    return Err(
                        "representation demand disagrees with its complete selected meaning",
                    );
                }
            }
            remaining = &remaining[count..];
        }
        Ok(())
    }
}

fn lookup_sorted<T: Ord>(slice: &[T], target: &T) -> Option<usize> {
    let first = slice.first()?;
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search(target)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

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
