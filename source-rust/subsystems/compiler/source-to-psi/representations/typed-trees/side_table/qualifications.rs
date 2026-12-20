// Stage 03 keeps declared parents separate from refinement. Only declared
// parents can authorize a provider for a different boundary service.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TraitRelations {
    pub symbol: u32,
    pub parents: Vec<u32>,
    pub refines: Option<u32>,
    pub is_refinement: bool,
}

impl TraitRelations {
    fn bases(&self) -> impl Iterator<Item = u32> + '_ {
        self.parents.iter().copied().chain(self.refines)
    }
}

/// Independent first matches in declaration order, before specialization.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct DomainQualification {
    pub semantic: Option<u32>,
    pub policy: Option<u32>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct Qualifications {
    traits: Vec<TraitRelations>,
    // A missing row leaves carrier-dependent selection to specialization.
    domains: Vec<(u32, DomainQualification)>,
}

impl Qualifications {
    pub fn bind_trait(&mut self, relations: TraitRelations) {
        match self
            .traits
            .binary_search_by_key(&relations.symbol, |row| row.symbol)
        {
            Ok(index) => self.traits[index] = relations,
            Err(index) => self.traits.insert(index, relations),
        }
    }

    fn relations(&self, symbol: u32) -> Option<&TraitRelations> {
        let index = self
            .traits
            .binary_search_by_key(&symbol, |row| row.symbol)
            .ok()?;
        self.traits.get(index)
    }

    pub fn provides_service(&self, supplied: u32, required: u32) -> bool {
        required != 0
            && (supplied == required || self.walk(supplied, false).any(|symbol| symbol == required))
    }

    pub fn inherits(&self, supplied: u32, required: u32) -> bool {
        required != 0
            && (supplied == required || self.ancestry(supplied).any(|symbol| symbol == required))
    }

    /// Visit the declaration and each inherited or refined trait once.
    pub fn ancestry(&self, symbol: u32) -> impl Iterator<Item = u32> + '_ {
        self.walk(symbol, true)
    }

    fn walk(&self, symbol: u32, include_refinements: bool) -> impl Iterator<Item = u32> + '_ {
        let mut pending = vec![symbol];
        let mut cursor = 0;
        std::iter::from_fn(move || {
            let current = *pending.get(cursor)?;
            cursor += 1;
            if let Some(row) = self.relations(current) {
                for parent in row
                    .parents
                    .iter()
                    .copied()
                    .chain(row.refines.filter(|_| include_refinements))
                {
                    if parent != 0 && !pending.contains(&parent) {
                        pending.push(parent);
                    }
                }
            }
            (current != 0).then_some(current)
        })
    }

    /// Static arguments may meet a refined bound through a common base.
    /// Return that base so the caller can project and compare its arguments.
    pub fn static_argument_target(&self, supplied: u32, required: u32) -> Option<u32> {
        if self.inherits(supplied, required) {
            return Some(required);
        }
        let bound = self.relations(required)?;
        if !bound.is_refinement {
            return None;
        }
        bound.bases().find(|&base| self.inherits(supplied, base))
    }

    /// Lowered selections can follow the required trait's refinement chain,
    /// but cannot substitute an arbitrary parent of the requirement.
    pub fn satisfies(&self, supplied: u32, mut required: u32) -> bool {
        for _ in 0..=self.traits.len() {
            if self.inherits(supplied, required) {
                return true;
            }
            let Some(base) = self.relations(required).and_then(|row| row.refines) else {
                return false;
            };
            required = base;
        }
        false
    }

    pub fn bind_domain(&mut self, slot: u32, qualification: DomainQualification) {
        match self.domains.binary_search_by_key(&slot, |row| row.0) {
            Ok(index) => self.domains[index].1 = qualification,
            Err(index) => self.domains.insert(index, (slot, qualification)),
        }
    }

    pub fn domain(&self, slot: u32) -> Option<DomainQualification> {
        let index = self.domains.binary_search_by_key(&slot, |row| row.0).ok()?;
        Some(self.domains[index].1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn provider_inheritance_excludes_refinement_and_terminates_on_cycles() {
        let mut qualifications = Qualifications::default();
        for (symbol, parents, refines) in [
            (3, vec![2], None),
            (2, vec![3], Some(1)),
            (4, vec![1], None),
        ] {
            qualifications.bind_trait(TraitRelations {
                symbol,
                parents,
                refines,
                is_refinement: refines.is_some(),
            });
        }
        assert!(qualifications.provides_service(3, 2));
        assert!(!qualifications.provides_service(3, 1));
        assert!(qualifications.inherits(3, 1));
        assert_eq!(qualifications.static_argument_target(4, 2), Some(1));
        assert!(qualifications.satisfies(4, 2));
        assert!(!qualifications.satisfies(1, 4));
        assert!(!qualifications.satisfies(3, 9));
        assert!(!qualifications.provides_service(0, 0));
    }
}
