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

pub(super) type Dependencies = Option<BTreeSet<Dependency>>;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Facts(pub(super) BTreeMap<Fact, Dependencies>);

pub(super) fn combine_dependencies(left: &mut Dependencies, right: &Dependencies) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => {
            let previous_len = left.len();
            for dependency in right {
                if !left.contains(dependency) {
                    left.insert(dependency.clone());
                }
            }
            left.len() != previous_len
        }
        (left, None) => left.take().is_some(),
        (None, Some(_)) => false,
    }
}

impl Facts {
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
        match self.0.entry(fact) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(dependencies);
            }
            std::collections::btree_map::Entry::Occupied(mut entry) => {
                combine_dependencies(entry.get_mut(), &dependencies);
            }
        }
    }

    /// Every copy reads the same pre-operation state. Copying a subtree
    /// transports only memberships of that subtree, never its ancestors.
    pub(super) fn transferred(
        &self,
        transfers: &[(DescriptorLocation, DescriptorLocation)],
    ) -> Vec<(Fact, Dependencies)> {
        transfers
            .iter()
            .flat_map(|(source, destination)| {
                self.0.iter().filter_map(move |(fact, dependencies)| {
                    let Subject::Storage {
                        version: ContentPlaceVersion::Current,
                        location,
                    } = &fact.subject
                    else {
                        return None;
                    };
                    let dependencies = dependencies.as_ref().map(|dependencies| {
                        dependencies
                            .iter()
                            .map(|dependency| dependency.transported(source, destination))
                            .collect()
                    });
                    Some((
                        Fact {
                            subject: Subject::Storage {
                                version: ContentPlaceVersion::Current,
                                location: location.transported(source, destination)?,
                            },
                            domain: fact.domain,
                        },
                        dependencies,
                    ))
                })
            })
            .collect()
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
        self.0
            .keys()
            .filter_map(|fact| {
                let (
                    Subject::Storage {
                        version: ContentPlaceVersion::Current,
                        location,
                    },
                    Domain::Scalar(domain),
                ) = (&fact.subject, fact.domain)
                else {
                    return None;
                };
                (location == source).then_some((
                    Fact {
                        subject: Subject::Value(destination),
                        domain: Domain::Scalar(domain),
                    },
                    Some(BTreeSet::new()),
                ))
            })
            .collect()
    }

    pub(super) fn scalar_store(
        &self,
        source: ValueId,
        destination: &DescriptorLocation,
    ) -> Vec<(Fact, Dependencies)> {
        self.0
            .keys()
            .filter_map(|fact| {
                let (Subject::Value(value), Domain::Scalar(domain)) = (&fact.subject, fact.domain)
                else {
                    return None;
                };
                (*value == source).then_some((
                    Fact {
                        subject: Subject::Storage {
                            version: ContentPlaceVersion::Current,
                            location: destination.clone(),
                        },
                        domain: Domain::Scalar(domain),
                    },
                    Some(BTreeSet::from([Dependency::ValueImage(
                        destination.clone(),
                    )])),
                ))
            })
            .collect()
    }

    pub(super) fn proves(&self, module: &TerminalModule, query: &Fact) -> bool {
        if self.0.contains_key(query) {
            return true;
        }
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
        self.0
            .range(first..)
            .take_while(|(fact, _)| fact.subject == query.subject)
            .any(|(fact, _)| domain_supplies(module, fact.domain, query.domain))
    }

    fn retain_current_if(&mut self, keep: impl Fn(&Dependencies) -> bool) {
        self.0.retain(|fact, dependencies| match fact.subject {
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
        self.0.retain(|fact, dependencies| {
            let Some(incoming) = incoming.0.get(fact) else {
                changed = true;
                return false;
            };
            changed |= combine_dependencies(dependencies, incoming);
            true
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
