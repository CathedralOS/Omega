// Content partition and decomposition conservation checking.
//
// When a machine opens (destructures) an owned content-bearing record or rebuilds its storage,
// identity forwarding alone can no longer prove conservation. Here we enforce two linked halves:
// 1. `require_decomposition_laws` checks that every independent content-bearing qualification on
//    an opened input (or call result) is covered by a normal-return conservation law on the
//    machine.
// 2. `checked_return` parses a law into its canonical `Exchange` (`Entry` inputs vs. `Current`
//    outputs), verifies that every input owns its exact projection and that the outputs cover
//    every declared or promised occurrence of each output domain on the result, and delegates the
//    path-sensitive custody and geometry proof to `returns::check`.
// `checked_casts` runs `checked_return` across a machine's conservation laws to collect the exact
// `(EdgeId, PlaceId, StructuralDomainId)` arrivals where constructed children cross a
// qualification-changing edge under a proved law.

// Scope boundary: this module handles owned whole-record inputs and static structural output paths
// whose domains carry a conserved content projection without operation-governing access rules
// (issuance-only policies are allowed; byte predicates and reader/writer/observation rules are
// refused). Unchanged identity forwarding lives in `forwarding.rs`, though a 1-to-1 law whose body
// opens and rebuilds storage falls back here.

mod intervals;
#[path = "returns/returns.rs"]
mod returns;

use semantic_vocabulary::{
    ClaimId, ContentConservation, ContentPlaceVersion, ContentProjectionIdentity,
    ContentStructuralPlace, ContentTerm, EdgeId, PlaceId, Proposition, StructuralDomainId,
};
use terminal_psi::{StructuralAccess, StructuralArgument, TerminalMachine, TerminalModule};

/// Opening an owned input whose qualification no law of the machine conserves.
pub(crate) static UNCONSERVED_OPENING: &str = "this destructuring opens an owned input whose content-bearing qualification no conservation law of this machine accounts for: independent qualifications conserve separately, so each needs its own law";

/// Opening a content-bearing wrapper changes its storage disposition. Each
/// exact qualification must still be accounted for by a normal-return law,
/// which the checker proves independently against the actual returned pieces.
///
/// The answer is `true` for the machine's own owned input, whose law must name
/// it, and `false` for a record the body received from a call, whose law must
/// have a proof that follows this opening. That proof reads the body's
/// published claims, so a walk that runs before they exist passes
/// `claims_published: false` and only requires the law to be declared.
pub(crate) fn require_decomposition_laws(
    module: &TerminalModule,
    machine: &TerminalMachine,
    subject: &StructuralArgument,
    claims_published: bool,
) -> Result<bool, &'static str> {
    let conserved = |id: &StructuralDomainId, carrier| {
        let domain = module
            .structural_domain(*id)
            .ok_or("qualified decomposition refers to an absent domain")?;
        domain
            .content_projection
            .as_ref()
            .filter(|_| {
                domain.carrier == carrier
                    && domain.byte_predicate.is_none()
                    && !domain
                        .access_policy
                        .as_ref()
                        .is_some_and(|policy| policy.has_operation_rules())
            })
            .ok_or("qualified decomposition has a domain without a conserved content projection")
    };
    fn laws<'a>(
        machine: &'a TerminalMachine,
        owner: &'a terminal_psi::StructuralContentProjection,
    ) -> impl Iterator<Item = (&'a ContentConservation, Exchange<'a>)> {
        machine.ensures.iter().filter_map(move |clause| {
            let Proposition::ContentConservation(law) = &clause.proposition else {
                return None;
            };
            Exchange::read(law)
                .filter(|exchange| {
                    *law.algebra() == owner.algebra
                        && exchange
                            .inputs
                            .iter()
                            .any(|input| input.projection == owner.identity)
                })
                .map(|exchange| (law, exchange))
        })
    }
    let Some(formal) = machine
        .structural_parameters
        .iter()
        .find(|formal| formal.place == subject.place)
    else {
        let received = machine
            .structural_parameter(subject.place)
            .map(|formal| (formal.structural_type, &formal.qualifications))
            .or_else(|| {
                let (producer, carrier) = machine.producing_operation(subject.place)?;
                Some((carrier, &producer.result.as_structural()?.qualifications))
            })
            .filter(|(_, qualifications)| subject.path.is_empty() && !qualifications.is_empty());
        let (carrier, qualifications) =
            received.ok_or("qualified decomposition requires its exact owned content input")?;
        for id in qualifications {
            let owner = conserved(id, carrier)?;
            // A well-formed law the body does not prove is the program's
            // error, reported by that law's own obligation; only a law that
            // cannot describe this opening leaves the decomposition unchecked.
            if !laws(machine, owner).any(|(law, _)| {
                !claims_published
                    || !matches!(
                        checked_return(
                            module,
                            crate::descriptor_lifetimes::locations::IndexedOrSlice::Slice(
                                &module.types.structural_types,
                            ),
                            machine,
                            law,
                        ),
                        Err(Failure::Invalid(_))
                    )
            }) {
                return Err(
                    "qualified decomposition of a call result requires a proved conservation law for its projection",
                );
            }
        }
        return Ok(false);
    };
    if formal.access != StructuralAccess::Owned
        || !subject.path.is_empty()
        || formal.qualifications.is_empty()
        || !formal.projected_qualifications.is_empty()
        || !formal.additional_input_qualifications.is_empty()
    {
        return Err("qualified decomposition requires its exact owned content input");
    }
    let result = machine
        .result
        .structural()
        .ok_or("qualified decomposition requires an owned structural result")?;
    let types = std::cell::LazyCell::new(|| {
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types)
    });
    for id in &formal.qualifications {
        let owner = conserved(id, formal.structural_type)?;
        let covered = laws(machine, owner).any(|(law, exchange)| {
            let names_input = exchange.inputs.iter().any(|input| {
                input.projection == owner.identity && input.place.root == formal.place
            });
            let outputs_on_result = exchange
                .outputs
                .iter()
                .all(|output| output.place.root == result.place);
            if !(names_input && outputs_on_result) {
                return false;
            }
            if is_partition(law) {
                return true;
            }
            // A non-partition law licenses opening its input only when every
            // output projection's domain is declared or promised on the result
            // (including through a boundary requirement this machine implements).
            let indexed = crate::descriptor_lifetimes::locations::IndexedOrSlice::Indexed(&types);
            exchange.outputs.iter().all(|output| {
                output_domain_declared_or_promised(
                    module,
                    indexed,
                    machine,
                    result,
                    output,
                    law.algebra(),
                )
            })
        });
        if !covered {
            // With no law for this projection at all, opening the input lets
            // its content leave custody unaccounted: independent
            // qualifications conserve separately.
            if laws(machine, owner).next().is_none() {
                return Err(UNCONSERVED_OPENING);
            }
            return Err(
                "qualified decomposition requires a partition law for each independent input projection",
            );
        }
    }
    Ok(true)
}

fn output_domain_declared_or_promised(
    module: &TerminalModule,
    types: crate::descriptor_lifetimes::locations::IndexedOrSlice<'_>,
    machine: &TerminalMachine,
    result: &terminal_psi::StructuralResultDeclaration,
    output: &ExchangeTerm<'_>,
    algebra: &semantic_vocabulary::ContentAlgebra,
) -> bool {
    let Some(path) = super::structural_path(
        types,
        &module.identities,
        result.structural_type,
        &output.place.segments,
    ) else {
        return false;
    };
    let Some((canonical, carrier)) =
        crate::canonical_static_projection(types, result.structural_type, &path)
    else {
        return false;
    };
    let Some(domain) =
        crate::exactly_one::exactly_one(module.types.structural_domains.iter(), |domain| {
            domain.carrier == carrier.id
                && domain.content_projection.as_ref().is_some_and(|owner| {
                    owner.identity == output.projection && owner.algebra == *algebra
                })
        })
    else {
        return false;
    };
    let declared = path.is_empty() && result.qualifications.contains(&domain.id)
        || result.projected_qualifications.iter().any(|qualification| {
            qualification.domain == domain.id
                && terminal_psi::StructuralPathQualification::selected_suffix(
                    &qualification.path,
                    &path,
                ) == Some(&[])
        });
    declared
        || machine.membership_ensures.iter().any(|fact| {
            matches!(
                fact,
                terminal_psi::RuntimeDomainMembership::Structural {
                    root,
                    version: ContentPlaceVersion::Current,
                    domain: id,
                    path,
                } if *root == result.place && *id == domain.id && *path == canonical
            )
        })
        || super::declarations::boundary_promises_result(
            module, machine.id, &path, &canonical, domain.id,
        )
}

/// `ensures result in D` over the whole result.
fn promises_whole_result(
    machine: &TerminalMachine,
    result: PlaceId,
    domain: StructuralDomainId,
) -> bool {
    machine.membership_ensures.iter().any(|fact| {
        matches!(fact,
            terminal_psi::RuntimeDomainMembership::Structural { root, path, version: ContentPlaceVersion::Current, domain: id }
            if *root == result && *id == domain && path.is_empty())
    })
}

pub(super) fn is_partition(law: &ContentConservation) -> bool {
    matches!(law.right(), ContentTerm::Separate(_))
}

pub(super) struct ExchangeTerm<'a> {
    pub(super) projection: ContentProjectionIdentity,
    pub(super) place: &'a ContentStructuralPlace,
}

/// The term order is canonical. Entry/current ownership determines the
/// direction, so the same equation describes splitting, joining, and
/// cross-projection custody transfers within one content algebra.
pub(super) struct Exchange<'a> {
    pub(super) inputs: Vec<ExchangeTerm<'a>>,
    pub(super) outputs: Vec<ExchangeTerm<'a>>,
}

impl<'a> Exchange<'a> {
    pub(super) fn read(law: &'a ContentConservation) -> Option<Self> {
        fn terms(term: &ContentTerm) -> Option<&[ContentTerm]> {
            match term {
                ContentTerm::Separate(parts) if parts.len() >= 2 => Some(parts),
                ContentTerm::Separate(_) => None,
                one => Some(std::slice::from_ref(one)),
            }
        }
        let left = terms(law.left())?;
        let ContentTerm::Projection { subject, .. } = left.first()? else {
            return None;
        };
        let subjects = |side: &'a [ContentTerm], version| {
            side.iter()
                .map(|term| match term {
                    ContentTerm::Projection {
                        projection,
                        subject,
                    } if subject.version == version => Some(ExchangeTerm {
                        projection: *projection,
                        place: subject,
                    }),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
        };
        let right = terms(law.right())?;
        let (entries, results) = match subject.version {
            ContentPlaceVersion::Entry => (left, right),
            ContentPlaceVersion::Current => (right, left),
        };
        let inputs = subjects(entries, ContentPlaceVersion::Entry)?;
        let outputs = subjects(results, ContentPlaceVersion::Current)?;
        inputs
            .iter()
            .all(|term| term.place.segments.is_empty())
            .then_some(Self { inputs, outputs })
    }
}

/// A conservation proof can be well formed without establishing its equation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Failure {
    Unproved(&'static str), // Well-formed law the body fails to establish; reported on the clause's obligation.
    Invalid(&'static str),  // Law shape or body structure cannot be read as a partition proof.
}

impl Failure {
    pub(super) fn at(
        self,
        obligation: semantic_vocabulary::ObligationId,
    ) -> super::ConservationRefusal {
        match self {
            Self::Unproved(detail) => super::ConservationRefusal {
                detail,
                unproved: Some(obligation),
            },
            Self::Invalid(detail) => detail.into(),
        }
    }
}

impl From<&'static str> for Failure {
    fn from(detail: &'static str) -> Self {
        // Content opened from outside the law's inputs is a law the body
        // does not keep, not a body the checker cannot read.
        if std::ptr::eq(detail, returns::OUTSIDE_CUSTODY) {
            Self::Unproved(detail)
        } else {
            Self::Invalid(detail)
        }
    }
}

// Sorted, deduplicated set of `(edge, destination_place, domain)` arrivals licensed by proved
// conservation laws, queried via binary search and combined with linear merge.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Casts(Vec<(EdgeId, PlaceId, StructuralDomainId)>);

impl Casts {
    pub(super) fn new() -> Self {
        Self(Vec::new())
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn contains(&self, item: &(EdgeId, PlaceId, StructuralDomainId)) -> bool {
        self.0.binary_search(item).is_ok()
    }

    pub(super) fn insert(&mut self, item: (EdgeId, PlaceId, StructuralDomainId)) {
        if let Some(last) = self.0.last() {
            if item > *last {
                self.0.push(item);
                return;
            }
            if item == *last {
                return;
            }
        } else {
            self.0.push(item);
            return;
        }
        if let Err(position) = self.0.binary_search(&item) {
            self.0.insert(position, item);
        }
    }

    pub(super) fn retain(
        &mut self,
        keep: impl FnMut(&(EdgeId, PlaceId, StructuralDomainId)) -> bool,
    ) {
        self.0.retain(keep);
    }

    fn merge(&mut self, other: Self) {
        if other.0.is_empty() {
            return;
        }
        if self.0.is_empty() {
            self.0 = other.0;
            return;
        }
        if self.0.last().is_some_and(|last| last < &other.0[0]) {
            self.0.extend(other.0);
            return;
        }
        let mut merged = Vec::with_capacity(self.0.len() + other.0.len());
        let mut left_cursor = 0usize;
        let mut right_cursor = 0usize;
        while left_cursor < self.0.len() && right_cursor < other.0.len() {
            match self.0[left_cursor].cmp(&other.0[right_cursor]) {
                std::cmp::Ordering::Less => {
                    merged.push(self.0[left_cursor]);
                    left_cursor += 1;
                }
                std::cmp::Ordering::Greater => {
                    merged.push(other.0[right_cursor]);
                    right_cursor += 1;
                }
                std::cmp::Ordering::Equal => {
                    merged.push(self.0[left_cursor]);
                    left_cursor += 1;
                    right_cursor += 1;
                }
            }
        }
        merged.extend_from_slice(&self.0[left_cursor..]);
        merged.extend_from_slice(&other.0[right_cursor..]);
        self.0 = merged;
    }
}

pub(super) struct Proof {
    pub(super) inputs: Vec<ClaimId>, // Consumed entry claims accounted for by this law.
    arrivals: Casts,                 // Qualification-changing edge arrivals backed by this proof.
}

/// Recompute each transferred projection once for this body's cast sites.
pub(crate) fn checked_casts(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<Casts, super::ConservationRefusal> {
    let mut casts = Casts::new();
    let mut unproved = None;
    let types = std::cell::LazyCell::new(|| {
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types)
    });
    for clause in &machine.ensures {
        if let Proposition::ContentConservation(law) = &clause.proposition {
            let indexed = crate::descriptor_lifetimes::locations::IndexedOrSlice::Indexed(&types);
            // An equation between one input and one result may instead hold
            // by forwarding the unchanged claim, which casts nothing.
            let proof = match checked_return(module, indexed, machine, law) {
                Ok(proof) => proof,
                Err(failure) if !is_partition(law) => {
                    if matches!(failure, Failure::Unproved(_)) {
                        unproved.get_or_insert(failure.at(clause.obligation));
                    }
                    continue;
                }
                Err(failure) => return Err(failure.at(clause.obligation)),
            };
            casts.merge(proof.arrivals);
        }
    }
    // A cast asked for this roster. When no law transfers anything, name the
    // rebuilt equation that lacks its proof instead of the cast.
    if let (true, Some(refusal)) = (casts.is_empty(), unproved) {
        return Err(refusal);
    }
    if !casts.is_empty() {
        super::forwarding::validate_claims(module, None, machine)?;
    }
    Ok(casts)
}

/// Derive the geometry from the field initializers on each actual return.
/// The equation identifies which owned inputs and result fields to compare.
pub(super) fn checked_return(
    module: &TerminalModule,
    types: crate::descriptor_lifetimes::locations::IndexedOrSlice<'_>,
    machine: &TerminalMachine,
    law: &ContentConservation,
) -> Result<Proof, Failure> {
    let exchange = Exchange::read(law)
        .ok_or("partition requires owned projections between inputs and returned pieces")?;
    let mut input_places = Vec::with_capacity(exchange.inputs.len());
    let mut input_domains = Vec::with_capacity(exchange.inputs.len());
    let mut inputs = Vec::with_capacity(exchange.inputs.len());
    let mut claims = Vec::with_capacity(exchange.inputs.len());
    for entry in &exchange.inputs {
        let formal = machine
            .structural_parameter(entry.place.root)
            .ok_or("partition input must name an owned formal")?;
        let domain =
            crate::exactly_one::exactly_one(module.types.structural_domains.iter(), |domain| {
                domain.carrier == formal.structural_type
                    && domain.content_projection.as_ref().is_some_and(|owner| {
                        owner.identity == entry.projection && owner.algebra == *law.algebra()
                    })
            })
            .ok_or("partition input has no exact owner projection")?;
        if formal.access != StructuralAccess::Owned || !formal.qualifications.contains(&domain.id) {
            return Err("partition input must own the projection on its exact carrier".into());
        }
        let claim =
            crate::exactly_one::exactly_one(machine.content_entry_claims.iter(), |binding| {
                binding.input == *entry.place
                    && binding.projections.iter().any(|projected| {
                        projected.projection == entry.projection
                            && projected.algebra == *law.algebra()
                    })
            })
            .ok_or("partition needs the consumed entry carrying its exact projection")?;
        input_places.push(formal.place);
        input_domains.push(domain.id);
        inputs.push(returns::Input {
            place: formal.place,
            projection: entry.projection,
        });
        claims.push(claim.claim);
    }
    if input_places.len() > 1 {
        if !input_places.is_sorted() {
            input_places.sort_unstable();
        }
        if !claims.is_sorted() {
            claims.sort_unstable();
        }
        if input_places.windows(2).any(|pair| pair[0] == pair[1])
            || claims.windows(2).any(|pair| pair[0] == pair[1])
        {
            return Err("partition consumes the same entry claim more than once".into());
        }
    }
    let result = machine
        .result
        .structural()
        .ok_or("partition has no owned result")?;
    let mut outputs = Vec::with_capacity(exchange.outputs.len());
    let mut canonical_paths: crate::borrowed_storage::SegmentPool<
        semantic_vocabulary::CanonicalStructuralPathSegment,
    > = crate::borrowed_storage::SegmentPool::default();
    let mut domain_entries: Vec<(StructuralDomainId, usize)> =
        Vec::with_capacity(exchange.outputs.len());
    for subject in &exchange.outputs {
        if subject.place.root != result.place {
            return Err("partition changes its returned subject".into());
        }
        let path = super::structural_path(
            types,
            &module.identities,
            result.structural_type,
            &subject.place.segments,
        )
        .ok_or("partition refers to an unknown returned field")?;
        let (field, carrier) =
            crate::canonical_static_projection(types, result.structural_type, &path)
                .ok_or("partition output must be a static structural place")?;
        let domain =
            crate::exactly_one::exactly_one(module.types.structural_domains.iter(), |domain| {
                domain.carrier == carrier.id
                    && domain.content_projection.as_ref().is_some_and(|owner| {
                        owner.identity == subject.projection && owner.algebra == *law.algebra()
                    })
            })
            .ok_or("partition output has no exact owner projection")?;
        // Pure same-domain partitioning (`split`/`merge`) needs no issuer route,
        // but transferring conserved measure into a different sealed carrier
        // application (for example `ReadWrite -> ReadOnly` attenuation vs. an
        // unauthorized `ReadOnly -> ReadWrite` escalation) requires an explicit
        // issuer route on the target domain.
        if let Some(routes) = &domain.establishment_routes
            && input_domains
                .iter()
                .any(|input_domain| *input_domain != domain.id)
        {
            let authorized = machine.declaration.as_ref().is_some_and(|declaration| {
                routes.iter().any(|route| {
                    crate::domain_issuance::issuer_route_authorizes(
                        module,
                        machine,
                        declaration,
                        route,
                    )
                })
            });
            if !authorized {
                return Err(Failure::Unproved(
                    "cross-carrier conservation transfer requires an authorized issuer route",
                ));
            }
        }
        let owner = domain
            .content_projection
            .as_ref()
            .ok_or("partition domain has no content projection")?;
        let output_index = outputs.len();
        canonical_paths
            .push(&field)
            .ok_or("partition canonical path pool overflow")?;
        domain_entries.push((domain.id, output_index));
        outputs.push(returns::Output {
            path,
            domain: domain.id,
            projection: subject.projection,
            expression: &owner.expression,
        });
    }
    domain_entries.sort_unstable_by_key(|&(domain_id, _)| domain_id);
    let mut canonical_for_domain: Vec<&[semantic_vocabulary::CanonicalStructuralPathSegment]> =
        Vec::new();
    let mut paths_for_domain: Vec<&[terminal_psi::StructuralPathSegment]> = Vec::new();
    let mut declared: Vec<&[terminal_psi::StructuralPathSegment]> = Vec::new();
    for group in domain_entries.chunk_by(|left, right| left.0 == right.0) {
        let domain_id = group[0].0;
        canonical_for_domain.clear();
        paths_for_domain.clear();
        for &(_, output_index) in group {
            canonical_for_domain.push(
                canonical_paths
                    .get(output_index)
                    .expect("canonical path recorded for output"),
            );
            paths_for_domain.push(outputs[output_index].path.as_slice());
        }
        if canonical_for_domain.len() > 1 {
            if !canonical_for_domain.is_sorted() {
                canonical_for_domain.sort_unstable();
            }
            if canonical_for_domain
                .windows(2)
                .any(|pair| pair[0] == pair[1])
            {
                return Err("partition requires distinct results of each output domain".into());
            }
        }
        if paths_for_domain.len() > 1 {
            if !paths_for_domain.is_sorted() {
                paths_for_domain.sort_unstable();
            }
            paths_for_domain.dedup();
        }
        declared.clear();
        declared.extend(
            result
                .projected_qualifications
                .iter()
                .filter(|qualification| qualification.domain == domain_id)
                .map(|qualification| qualification.path.as_ref()),
        );
        // A whole result promised in the domain (`ensures result in D`) is an
        // occurrence too: the law is what establishes that promise.
        if result.qualifications.contains(&domain_id)
            || promises_whole_result(machine, result.place, domain_id)
        {
            declared.push(&[]);
        }
        declared.extend(super::declarations::boundary_promised_result_paths(
            module,
            machine.id,
            result.structural_type,
            domain_id,
        ));
        if declared.len() > 1 && !declared.windows(2).all(|pair| pair[0] < pair[1]) {
            if !declared.is_sorted() {
                declared.sort_unstable();
            }
            declared.dedup();
        }
        let unaccounted = machine.membership_ensures.iter().any(|fact| matches!(fact,
            terminal_psi::RuntimeDomainMembership::Structural { root, path, version: ContentPlaceVersion::Current, domain: id }
            if *root == result.place && *id == domain_id && canonical_for_domain.binary_search(&path.as_slice()).is_err()
        ));
        let paths_match = paths_for_domain == declared;
        if unaccounted || !paths_match {
            return Err("partition must cover every returned occurrence of its domain".into());
        }
    }
    let arrivals = returns::check(module, types, machine, &inputs, &outputs, law.algebra())?;
    Ok(Proof {
        inputs: claims,
        arrivals,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use semantic_vocabulary::{
        BlockId, ContentAlgebra, ContentAlgebraKind, ContentProjectionExpression,
        ContentProjectionScalar, ContractId, StructuralTypeId,
    };
    use terminal_psi::{
        Block, ContractClause, MachineContract, RegisterTargetApplicability,
        StructuralContentProjection, StructuralDomainAccessPlan, StructuralDomainDeclaration,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralResultDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
        TerminalMachineResult, Terminator,
    };

    fn id<T: NumericId>(raw: u64) -> T {
        T::new(raw).unwrap()
    }

    #[test]
    fn issuance_only_access_policy_allows_conserved_decomposition_while_operation_rules_refuse() {
        let carrier_id: StructuralTypeId = id(1);
        let domain_id: StructuralDomainId = id(1);
        let algebra = ContentAlgebra {
            kind: ContentAlgebraKind::Quantity,
            parameter: "Bytes".into(),
        };
        let expression =
            ContentProjectionExpression::Quantity(ContentProjectionScalar::Natural("1".into()));
        let projection = ContentProjectionIdentity {
            domain: id(1),
            projection_report_fingerprint: expression.report_fingerprint(&algebra),
        };
        let make_module = |access_policy: Option<StructuralDomainAccessPlan>| {
            let mut module = TerminalModule::declarations();
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    identity: TerminalIdentityIndex(1),
                    id: carrier_id,
                    shape: StructuralTypeShape::Opaque,
                    multiplicity: StructuralMultiplicity::Linear,
                    owns_linear_claim: true,
                    no_code_affine_cleanup: false,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    requires: Vec::new(),
                    quotient_carrier: None,
                    scalar_restriction: None,
                });
            module
                .types
                .structural_domains
                .push(StructuralDomainDeclaration {
                    required_memberships: None,
                    complete_predicate_theory: false,
                    predicate: None,
                    id: domain_id,
                    semantic_domain: id(1),
                    identity: TerminalIdentityIndex(2),
                    carrier: carrier_id,
                    subject_identity: TerminalIdentityIndex(1),
                    byte_predicate: None,
                    establishment_routes: None,
                    access_policy,
                    content_projection: Some(StructuralContentProjection {
                        identity: projection,
                        algebra: algebra.clone(),
                        expression: expression.clone(),
                    }),
                });
            module
        };

        let block: BlockId = id(1);
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place: id(1),
                position: 0,
                structural_type: carrier_id,
                multiplicity: StructuralMultiplicity::Linear,
                access: StructuralAccess::Owned,
                qualifications: vec![domain_id].into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
        contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: id(2),
            structural_type: carrier_id,
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: vec![domain_id].into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        });
        let law = ContentConservation::new(
            algebra.clone(),
            ContentTerm::Projection {
                projection,
                subject: ContentStructuralPlace {
                    root: id(1),
                    version: ContentPlaceVersion::Entry,
                    segments: Vec::new(),
                },
            },
            ContentTerm::Separate(vec![
                ContentTerm::Projection {
                    projection,
                    subject: ContentStructuralPlace {
                        root: id(2),
                        version: ContentPlaceVersion::Current,
                        segments: vec![semantic_vocabulary::ContentPlaceSegment::Field(
                            "taken".into(),
                        )],
                    },
                },
                ContentTerm::Projection {
                    projection,
                    subject: ContentStructuralPlace {
                        root: id(2),
                        version: ContentPlaceVersion::Current,
                        segments: vec![semantic_vocabulary::ContentPlaceSegment::Field(
                            "rest".into(),
                        )],
                    },
                },
            ]),
        );
        contract.ensures.push(ContractClause {
            obligation: id(1),
            proposition: Proposition::ContentConservation(law),
        });
        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: id(1),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block,
            blocks: vec![Block::plain(
                block,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: id(1),
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract,
        };
        let subject = StructuralArgument {
            place: id(1),
            path: Vec::new().into(),
            access: StructuralAccess::Owned,
        };

        let root = schema_reflection::SchemaNodeHandle::from_index(1);
        let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
            vec![
                schema_reflection::SchemaNode::Invalid,
                schema_reflection::SchemaNode::Declaration(
                    schema_reflection::DeclarationDescription {
                        owner_identity: "test::Extent".into(),
                        identity_is_hermetic: true,
                        name: "Extent".into(),
                        shape: schema_reflection::SchemaShape::Empty,
                        supply: "Ordinary".into(),
                        multiplicity: "Linear".into(),
                        type_parameters: Vec::new(),
                        lifetime_parameters: Vec::new(),
                        parameter_references: Vec::new(),
                        application_identity: Some("test::Extent".into()),
                        members: Vec::new(),
                        retired_identities: Vec::new(),
                    },
                ),
            ],
            root,
            schema_reflection::SchemaQueryAuthority::OwningScope {
                requester_identity: "test::Extent".into(),
            },
            Vec::new(),
        )
        .unwrap();

        // Issuance-only policy (no operation rules) permits conserved decomposition.
        let issuance_only = StructuralDomainAccessPlan {
            schema: schema.clone(),
            issuance: Some(Vec::new()),
            readers: Vec::new(),
            writers: Vec::new(),
            consumers: Vec::new(),
            auto_cleanup: None,
            observations: Vec::new(),
            reach: Default::default(),
        };
        assert!(!issuance_only.has_operation_rules());
        assert_eq!(
            require_decomposition_laws(&make_module(Some(issuance_only)), &machine, &subject, true),
            Ok(true)
        );

        // Operation-governing policy (e.g. reader rules) still refuses decomposition.
        let with_readers = StructuralDomainAccessPlan {
            schema,
            issuance: None,
            readers: vec![((root, Some(Vec::new())), Vec::new())],
            writers: Vec::new(),
            consumers: Vec::new(),
            auto_cleanup: None,
            observations: Vec::new(),
            reach: Default::default(),
        };
        assert!(with_readers.has_operation_rules());
        assert_eq!(
            require_decomposition_laws(&make_module(Some(with_readers)), &machine, &subject, true),
            Err("qualified decomposition has a domain without a conserved content projection")
        );
    }
}
