// Defines the sorted `Facts` lattice, `DependencySet` tracking of value images vs. referents, transfer/invalidation rules, and `MembershipError`.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Subject {
    Value(ValueId),
    Storage {
        version: ContentPlaceVersion,
        location: DescriptorLocation,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Fact {
    pub(super) subject: Subject,
    pub(super) domain: Domain,
}

impl Fact {
    pub(super) fn needs_projection_evidence(&self) -> bool {
        matches!(&self.subject, Subject::Storage { location, .. }
            if location.path.iter().any(|step| !matches!(step, DescriptorPathSegment::Field(_))))
    }

    pub(super) fn has_case_projection(&self) -> bool {
        matches!(&self.subject, Subject::Storage { location, .. }
            if location.path.iter().any(|step| matches!(step, DescriptorPathSegment::Case(_))))
    }
}

/// None retains an unknown indirect dependency: any possible write
/// invalidates it. Known dependencies include the subject's storage and the
/// actual storage reached through its contained references.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Dependency {
    ValueImage(DescriptorLocation),
    Referent(DescriptorLocation),
}

impl Dependency {
    pub(super) fn location(&self) -> &DescriptorLocation {
        match self {
            Self::ValueImage(location) | Self::Referent(location) => location,
        }
    }
    pub(super) fn transported(
        &self,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> Self {
        match self {
            Self::ValueImage(location) => Self::ValueImage(
                location
                    .transported(source, destination)
                    .unwrap_or_else(|| location.clone()),
            ),
            // Storage reached through the copied reference itself is the
            // same storage behind the destination's copy of that reference.
            Self::Referent(location) => Self::Referent(
                location
                    .transported(source, destination)
                    .filter(|_| through_reference(location))
                    .unwrap_or_else(|| location.clone()),
            ),
        }
    }
}

/// A dependency that names storage only through a reference stored inside
/// the fact's subject, because the reference's target is not otherwise known.
fn through_reference(location: &DescriptorLocation) -> bool {
    location
        .path
        .iter()
        .any(|step| matches!(step, DescriptorPathSegment::Referent))
}

/// Installing the transferred value rewrites the carriers on the way to its
/// own stored reference, not the storage that reference reaches. A write that
/// continues through that reference still reaches the dependency.
fn rewrites_only_own_carrier(
    destination: &DescriptorLocation,
    referent: &DescriptorLocation,
    written: &DescriptorLocation,
) -> bool {
    let Some(crossing) = referent
        .path
        .iter()
        .position(|step| matches!(step, DescriptorPathSegment::Referent))
    else {
        return false;
    };
    referent.root == destination.root
        && destination.path.len() <= crossing
        && referent.path.starts_with(&destination.path)
        && written.root == referent.root
        && written.path.len() <= crossing
        && referent.path.starts_with(&written.path)
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct DependencySet(Vec<Dependency>); // Strictly ascending, deduplicated dependencies.

impl DependencySet {
    pub(super) fn new() -> Self {
        Self(Vec::new())
    }

    pub(super) fn insert(&mut self, dependency: Dependency) -> bool {
        if let Some(last) = self.0.last() {
            if *last < dependency {
                self.0.push(dependency);
                return true;
            }
            if *last == dependency {
                return false;
            }
        } else {
            self.0.push(dependency);
            return true;
        }
        match self.0.binary_search(&dependency) {
            Ok(_) => false,
            Err(insert_index) => {
                self.0.insert(insert_index, dependency);
                true
            }
        }
    }

    pub(super) fn retain(&mut self, keep: impl FnMut(&Dependency) -> bool) {
        self.0.retain(keep);
    }

    pub(super) fn iter(&self) -> std::slice::Iter<'_, Dependency> {
        self.0.iter()
    }
}

impl<const N: usize> From<[Dependency; N]> for DependencySet {
    fn from(items: [Dependency; N]) -> Self {
        let mut entries = items.into_iter().collect::<Vec<_>>();
        if entries.len() > 1 && !entries.windows(2).all(|pair| pair[0] < pair[1]) {
            if !entries.is_sorted() {
                entries.sort_unstable();
            }
            entries.dedup();
        }
        Self(entries)
    }
}

impl FromIterator<Dependency> for DependencySet {
    fn from_iter<I: IntoIterator<Item = Dependency>>(iter: I) -> Self {
        let mut entries = iter.into_iter().collect::<Vec<_>>();
        if entries.len() > 1 && !entries.windows(2).all(|pair| pair[0] < pair[1]) {
            if !entries.is_sorted() {
                entries.sort_unstable();
            }
            entries.dedup();
        }
        Self(entries)
    }
}

impl<'a> IntoIterator for &'a DependencySet {
    type Item = &'a Dependency;
    type IntoIter = std::slice::Iter<'a, Dependency>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

pub(super) type Dependencies = Option<DependencySet>;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Facts(pub(super) Vec<(Fact, Dependencies)>); // Sorted strictly ascending by `Fact` so range scans and meet intersections run linearly.

pub(super) fn combine_dependencies(left: &mut Dependencies, right: &Dependencies) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => {
            if right.0.is_empty() {
                return false;
            }
            if left.0.is_empty() {
                left.0 = right.0.clone();
                return true;
            }
            if left.0.last().is_some_and(|last| *last < right.0[0]) {
                left.0.extend(right.0.iter().cloned());
                return true;
            }
            let mut left_index = 0usize;
            let mut right_index = 0usize;
            while left_index < left.0.len() && right_index < right.0.len() {
                match left.0[left_index].cmp(&right.0[right_index]) {
                    std::cmp::Ordering::Less => left_index += 1,
                    std::cmp::Ordering::Equal => {
                        left_index += 1;
                        right_index += 1;
                    }
                    std::cmp::Ordering::Greater => break,
                }
            }
            if right_index == right.0.len() {
                return false;
            }
            let mut merged = Vec::with_capacity(left.0.len() + right.0.len());
            let mut left_iter = std::mem::take(&mut left.0).into_iter();
            let mut right_iter = right.0.iter();
            let mut next_left = left_iter.next();
            let mut next_right = right_iter.next();
            while let (Some(left_dep), Some(right_dep)) = (next_left.as_ref(), next_right) {
                match left_dep.cmp(right_dep) {
                    std::cmp::Ordering::Less => {
                        if let Some(dep) = next_left.take() {
                            merged.push(dep);
                        }
                        next_left = left_iter.next();
                    }
                    std::cmp::Ordering::Equal => {
                        if let Some(dep) = next_left.take() {
                            merged.push(dep);
                        }
                        next_left = left_iter.next();
                        next_right = right_iter.next();
                    }
                    std::cmp::Ordering::Greater => {
                        merged.push(right_dep.clone());
                        next_right = right_iter.next();
                    }
                }
            }
            if let Some(dep) = next_left {
                merged.push(dep);
            }
            merged.extend(left_iter);
            if let Some(dep) = next_right {
                merged.push(dep.clone());
            }
            merged.extend(right_iter.cloned());
            left.0 = merged;
            true
        }
        (left, None) => left.take().is_some(),
        (None, Some(_)) => false,
    }
}

impl Facts {
    #[cfg(test)]
    pub(super) fn get(&self, fact: &Fact) -> Option<&Dependencies> {
        self.0
            .binary_search_by(|(existing, _)| existing.cmp(fact))
            .ok()
            .map(|pos| &self.0[pos].1)
    }

    pub(super) fn contains_key(&self, fact: &Fact) -> bool {
        self.0
            .binary_search_by(|(existing, _)| existing.cmp(fact))
            .is_ok()
    }

    pub(super) fn range_from(&self, first: &Fact) -> &[(Fact, Dependencies)] {
        let start = self.0.partition_point(|(fact, _)| fact < first);
        &self.0[start..]
    }

    pub(super) fn range_from_mut(&mut self, first: &Fact) -> &mut [(Fact, Dependencies)] {
        let start = self.0.partition_point(|(fact, _)| fact < first);
        &mut self.0[start..]
    }

    /// Keep implied memberships on the same value before predecessor states
    /// meet, so a stronger domain on one path does not hide a shared fact.
    pub(super) fn insert_with_requirements(
        &mut self,
        module: &TerminalModule,
        fact: Fact,
        dependencies: Dependencies,
    ) {
        if let Some(required) = required_domains(module, fact.domain) {
            for domain in required {
                self.insert(
                    Fact {
                        subject: fact.subject.clone(),
                        domain,
                    },
                    dependencies.clone(),
                );
            }
        }
        self.insert(fact, dependencies);
    }

    pub(super) fn insert(&mut self, fact: Fact, dependencies: Dependencies) {
        match self.0.binary_search_by(|(existing, _)| existing.cmp(&fact)) {
            Ok(pos) => {
                combine_dependencies(&mut self.0[pos].1, &dependencies);
            }
            Err(pos) => {
                self.0.insert(pos, (fact, dependencies));
            }
        }
    }

    /// Every copy reads the same pre-operation state. Copying a subtree
    /// transports only memberships of that subtree, never its ancestors.
    pub(super) fn transferred(
        &self,
        transfers: &[(DescriptorLocation, DescriptorLocation)],
    ) -> Vec<(Fact, Dependencies)> {
        let min_domain = Domain::Scalar(ScalarDomainId::new(1).expect("domain IDs start at one"));
        let mut results = Vec::new();
        for (source, destination) in transfers {
            let first = Fact {
                subject: Subject::Storage {
                    version: ContentPlaceVersion::Current,
                    location: source.clone(),
                },
                domain: min_domain,
            };
            for (fact, dependencies) in self.range_from(&first).iter().take_while(|(fact, _)| {
                matches!(
                    &fact.subject,
                    Subject::Storage {
                        version: ContentPlaceVersion::Current,
                        location,
                    } if source.contains(location)
                )
            }) {
                let Subject::Storage {
                    version: ContentPlaceVersion::Current,
                    location,
                } = &fact.subject
                else {
                    unreachable!("range filter matched Current storage");
                };
                let Some(transported_location) = location.transported(source, destination) else {
                    continue;
                };
                let dependencies = dependencies.as_ref().map(|dependencies| {
                    dependencies
                        .iter()
                        .map(|dependency| dependency.transported(source, destination))
                        .collect()
                });
                results.push((
                    Fact {
                        subject: Subject::Storage {
                            version: ContentPlaceVersion::Current,
                            location: transported_location,
                        },
                        domain: fact.domain,
                    },
                    dependencies,
                ));
            }
        }
        results
    }

    /// The copy creates its destination image, but simultaneous writes still
    /// invalidate facts that depend on storage reached through references.
    pub(super) fn accept_transfers(
        &mut self,
        transfers: Vec<(Fact, Dependencies)>,
        writes: Option<&[DescriptorLocation]>,
    ) {
        for (fact, dependencies) in transfers {
            let destination = match &fact.subject {
                Subject::Storage { location, .. } => Some(location),
                Subject::Value(_) => None,
            };
            let survives = writes.is_some_and(<[DescriptorLocation]>::is_empty)
                || dependencies.as_ref().is_some_and(|dependencies| {
                    dependencies.iter().all(|dependency| match dependency {
                        Dependency::ValueImage(_) => true,
                        Dependency::Referent(referent) => writes.is_some_and(|writes| {
                            writes.iter().all(|written| {
                                !referent.overlaps(written)
                                    || destination.is_some_and(|destination| {
                                        rewrites_only_own_carrier(destination, referent, written)
                                    })
                            })
                        }),
                    })
                });
            if survives {
                self.insert(fact, dependencies);
            }
        }
    }

    pub(super) fn scalar_read(
        &self,
        source: &DescriptorLocation,
        destination: ValueId,
    ) -> Vec<(Fact, Dependencies)> {
        let first = Fact {
            subject: Subject::Storage {
                version: ContentPlaceVersion::Current,
                location: source.clone(),
            },
            domain: Domain::Scalar(ScalarDomainId::new(1).expect("domain IDs start at one")),
        };
        self.range_from(&first)
            .iter()
            .take_while(|(fact, _)| {
                matches!(
                    (&fact.subject, fact.domain),
                    (
                        Subject::Storage {
                            version: ContentPlaceVersion::Current,
                            location,
                        },
                        Domain::Scalar(_)
                    ) if location == source
                )
            })
            .map(|(fact, _)| {
                let Domain::Scalar(domain) = fact.domain else {
                    unreachable!("range filter matched Scalar domain");
                };
                (
                    Fact {
                        subject: Subject::Value(destination),
                        domain: Domain::Scalar(domain),
                    },
                    Some(DependencySet::new()),
                )
            })
            .collect()
    }

    pub(super) fn scalar_store(
        &self,
        source: ValueId,
        destination: &DescriptorLocation,
    ) -> Vec<(Fact, Dependencies)> {
        let first = Fact {
            subject: Subject::Value(source),
            domain: Domain::Scalar(ScalarDomainId::new(1).expect("domain IDs start at one")),
        };
        self.range_from(&first)
            .iter()
            .take_while(|(fact, _)| {
                matches!(
                    (&fact.subject, fact.domain),
                    (Subject::Value(value), Domain::Scalar(_)) if *value == source
                )
            })
            .map(|(fact, _)| {
                let Domain::Scalar(domain) = fact.domain else {
                    unreachable!("range filter matched Scalar domain");
                };
                (
                    Fact {
                        subject: Subject::Storage {
                            version: ContentPlaceVersion::Current,
                            location: destination.clone(),
                        },
                        domain: Domain::Scalar(domain),
                    },
                    Some(DependencySet::from([Dependency::ValueImage(
                        destination.clone(),
                    )])),
                )
            })
            .collect()
    }

    pub(super) fn proves(&self, module: &TerminalModule, query: &Fact) -> bool {
        if self.contains_key(query) {
            return true;
        }
        let is_scalar = matches!(query.domain, Domain::Scalar(_));
        let first = match query.domain {
            Domain::Scalar(_) => {
                Domain::Scalar(ScalarDomainId::new(1).expect("domain IDs start at one"))
            }
            Domain::Structural(_) => {
                Domain::Structural(StructuralDomainId::new(1).expect("domain IDs start at one"))
            }
        };
        let first = Fact {
            subject: query.subject.clone(),
            domain: first,
        };
        self.range_from(&first)
            .iter()
            .take_while(|(fact, _)| {
                fact.subject == query.subject
                    && matches!(fact.domain, Domain::Scalar(_)) == is_scalar
            })
            .any(|(fact, _)| domain_supplies(module, fact.domain, query.domain))
    }

    fn retain_current_if(&mut self, keep: impl Fn(&Dependencies) -> bool) {
        self.0.retain(|(fact, dependencies)| match fact.subject {
            Subject::Storage {
                version: ContentPlaceVersion::Current,
                ..
            } => keep(dependencies),
            Subject::Storage {
                version: ContentPlaceVersion::Entry,
                ..
            }
            | Subject::Value(_) => true,
        });
    }

    pub(super) fn invalidate_unknown_writes(
        &mut self,
        private_image: impl Fn(&DescriptorLocation) -> bool,
    ) {
        self.retain_current_if(|dependencies| {
            dependencies.as_ref().is_some_and(|deps| {
                deps.iter().all(|dep| {
                matches!(dep, Dependency::ValueImage(location) if private_image(location))
            })
            })
        });
    }

    pub(super) fn invalidate(&mut self, writes: &[DescriptorLocation]) {
        if !writes.is_empty() {
            self.retain_current_if(|dependencies| {
                dependencies.as_ref().is_some_and(|deps| {
                    deps.iter().all(|dep| {
                        writes
                            .iter()
                            .all(|written| !dep.location().overlaps(written))
                    })
                })
            });
        }
    }

    pub(super) fn intersect(&mut self, incoming: &Self) -> bool {
        let mut changed = false;
        let mut right_idx = 0usize;
        let right = &incoming.0;
        self.0.retain_mut(|(fact, dependencies)| {
            while right_idx < right.len() && &right[right_idx].0 < fact {
                right_idx += 1;
            }
            if right_idx < right.len() && &right[right_idx].0 == fact {
                changed |= combine_dependencies(dependencies, &right[right_idx].1);
                right_idx += 1;
                true
            } else {
                changed = true;
                false
            }
        });
        changed
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum MembershipFailure {
    Unavailable(Option<MachineId>),
    UnmetInput {
        machine: MachineId,
        site: CallSite,
    },
    /// A normal completion of `machine` reaches its exit without the routed
    /// membership its contract promises: a result annotation or `ensures`
    /// is an obligation, never evidence (authority.md, "Establishment
    /// routes").
    UnmetResult {
        machine: MachineId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MembershipError {
    pub(crate) failure: MembershipFailure,
    pub detail: &'static str,
}

impl MembershipError {
    pub(crate) fn machine(&self) -> Option<MachineId> {
        match self.failure {
            MembershipFailure::Unavailable(machine) => machine,
            MembershipFailure::UnmetInput { machine, .. }
            | MembershipFailure::UnmetResult { machine } => Some(machine),
        }
    }
}

pub(super) type Judged<T> = Result<T, MembershipError>;

pub(super) fn unavailable(
    machine: impl Into<Option<MachineId>>,
    detail: &'static str,
) -> MembershipError {
    MembershipError {
        failure: MembershipFailure::Unavailable(machine.into()),
        detail,
    }
}
