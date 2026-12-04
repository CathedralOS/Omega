//! Obligations retained when a consuming pattern opens a content-bearing record.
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
                    && domain
                        .access_policy
                        .as_ref()
                        .is_none_or(|policy| !policy.has_operation_rules())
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
                    exchange.projection == owner.identity && *law.algebra() == owner.algebra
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
                        checked_return(module, machine, law),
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
    for id in &formal.qualifications {
        let owner = conserved(id, formal.structural_type)?;
        // A law that is not a partition licenses opening its input only when
        // the result declares the same domain; otherwise the law names a
        // projection the result does not have and cannot stand for the input.
        let declared = result.qualifications.contains(id)
            || result
                .projected_qualifications
                .iter()
                .any(|qualification| qualification.domain == *id);
        let covered = laws(machine, owner).any(|(law, exchange)| {
            (declared || is_partition(law))
                && exchange
                    .inputs
                    .iter()
                    .any(|input| input.root == formal.place)
                && exchange
                    .outputs
                    .iter()
                    .all(|output| output.root == result.place)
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

/// The term order is canonical. Entry/current ownership determines the
/// direction, so the same equation describes splitting and joining.
struct Exchange<'a> {
    projection: ContentProjectionIdentity,
    inputs: Vec<&'a ContentStructuralPlace>,
    outputs: Vec<&'a ContentStructuralPlace>,
}

impl<'a> Exchange<'a> {
    fn read(law: &'a ContentConservation) -> Option<Self> {
        fn terms(term: &ContentTerm) -> Option<&[ContentTerm]> {
            match term {
                ContentTerm::Separate(parts) if parts.len() >= 2 => Some(parts),
                ContentTerm::Separate(_) => None,
                one => Some(std::slice::from_ref(one)),
            }
        }
        let left = terms(law.left())?;
        let ContentTerm::Projection {
            projection,
            subject,
        } = left.first()?
        else {
            return None;
        };
        let subjects = |side: &'a [ContentTerm], version| {
            side.iter()
                .map(|term| match term {
                    ContentTerm::Projection {
                        projection: owner,
                        subject,
                    } if owner == projection && subject.version == version => Some(subject),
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
            .all(|place| place.segments.is_empty())
            .then_some(Self {
                projection: *projection,
                inputs,
                outputs,
            })
    }
}

/// A conservation proof can be well formed without establishing its equation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Failure {
    Unproved(&'static str),
    Invalid(&'static str),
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

pub(crate) type Casts = std::collections::BTreeSet<(EdgeId, PlaceId, StructuralDomainId)>;

pub(super) struct Proof {
    pub(super) inputs: Vec<ClaimId>,
    domain: StructuralDomainId,
    arrivals: std::collections::BTreeSet<(EdgeId, PlaceId)>,
}

/// Recompute each transferred projection once for this body's cast sites.
pub(crate) fn checked_casts(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<Casts, super::ConservationRefusal> {
    let mut casts = Casts::new();
    let mut unproved = None;
    for clause in &machine.ensures {
        if let Proposition::ContentConservation(law) = &clause.proposition {
            // An equation between one input and one result may instead hold
            // by forwarding the unchanged claim, which casts nothing.
            let proof = match checked_return(module, machine, law) {
                Ok(proof) => proof,
                Err(failure) if !is_partition(law) => {
                    if matches!(failure, Failure::Unproved(_)) {
                        unproved.get_or_insert(failure.at(clause.obligation));
                    }
                    continue;
                }
                Err(failure) => return Err(failure.at(clause.obligation)),
            };
            casts.extend(
                proof
                    .arrivals
                    .into_iter()
                    .map(|(edge, place)| (edge, place, proof.domain)),
            );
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
    machine: &TerminalMachine,
    law: &ContentConservation,
) -> Result<Proof, Failure> {
    let exchange = Exchange::read(law)
        .ok_or("partition requires one owned projection between inputs and returned pieces")?;
    let projection = exchange.projection;
    let carrier = machine
        .structural_parameter(exchange.inputs[0].root)
        .ok_or("partition input must name an owned formal")?
        .structural_type;
    let domain =
        crate::exactly_one::exactly_one(module.types.structural_domains.iter(), |domain| {
            domain.carrier == carrier
                && domain.content_projection.as_ref().is_some_and(|owner| {
                    owner.identity == projection && owner.algebra == *law.algebra()
                })
        })
        .ok_or("partition input has no exact owner projection")?;
    let mut inputs = Vec::with_capacity(exchange.inputs.len());
    let mut claims = Vec::with_capacity(exchange.inputs.len());
    for entry in exchange.inputs {
        let formal = machine
            .structural_parameter(entry.root)
            .filter(|formal| {
                formal.access == StructuralAccess::Owned
                    && formal.structural_type == domain.carrier
                    && formal.qualifications.contains(&domain.id)
            })
            .ok_or("partition input must own the projection on its exact carrier")?;
        let claim =
            crate::exactly_one::exactly_one(machine.content_entry_claims.iter(), |binding| {
                binding.input == *entry
                    && binding
                        .projections
                        .iter()
                        .any(|p| p.projection == projection && p.algebra == *law.algebra())
            })
            .ok_or("partition needs the consumed entry carrying its exact projection")?;
        inputs.push(formal.place);
        claims.push(claim.claim);
    }
    inputs.sort_unstable();
    claims.sort_unstable();
    if inputs.windows(2).any(|pair| pair[0] == pair[1])
        || claims.windows(2).any(|pair| pair[0] == pair[1])
    {
        return Err("partition consumes the same entry claim more than once".into());
    }
    let owner = domain
        .content_projection
        .as_ref()
        .ok_or("partition domain has no content projection")?;
    let result = machine
        .result
        .structural()
        .ok_or("partition has no owned result")?;
    let mut output = Vec::new();
    let mut canonical = std::collections::BTreeSet::new();
    for subject in exchange.outputs {
        if subject.root != result.place {
            return Err("partition changes its returned subject".into());
        }
        let path = super::structural_path(
            module.types.structural_types.iter(),
            &module.identities,
            result.structural_type,
            &subject.segments,
        )
        .ok_or("partition refers to an unknown returned field")?;
        let (field, carrier) = crate::canonical_static_projection(
            module.types.structural_types.iter(),
            result.structural_type,
            &path,
        )
        .ok_or("partition output must be a static structural place")?;
        if carrier.id != domain.carrier || !canonical.insert(field) {
            return Err("partition requires distinct results of the exact input carrier".into());
        }
        output.push(path);
    }
    let mut declared = result
        .projected_qualifications
        .iter()
        .filter(|q| q.domain == domain.id)
        .map(|q| q.path.clone())
        .collect::<std::collections::BTreeSet<_>>();
    // A whole result promised in the domain (`ensures result in D`) is an
    // occurrence too: the law is what establishes that promise.
    if result.qualifications.contains(&domain.id)
        || promises_whole_result(machine, result.place, domain.id)
    {
        declared.insert(Vec::new());
    }
    let unaccounted = machine.membership_ensures.iter().any(|fact| matches!(fact,
        terminal_psi::RuntimeDomainMembership::Structural { root, path, version: ContentPlaceVersion::Current, domain: id }
        if *root == result.place && *id == domain.id && !canonical.contains(path)
    ));
    if unaccounted
        || output
            .iter()
            .cloned()
            .collect::<std::collections::BTreeSet<_>>()
            != declared
    {
        return Err("partition must cover every returned occurrence of its domain".into());
    }
    let arrivals = returns::check(
        module,
        machine,
        &inputs,
        &output,
        &owner.expression,
        &returns::Subject {
            identity: projection,
            algebra: law.algebra(),
        },
    )?;
    Ok(Proof {
        inputs: claims,
        domain: domain.id,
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
            kind: ContentAlgebraKind::CountedQuantity,
            parameter: "Bytes".into(),
        };
        let expression = ContentProjectionExpression::CountedQuantity(
            ContentProjectionScalar::Natural("1".into()),
        );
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
                qualifications: vec![domain_id],
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            });
        contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: id(2),
            structural_type: carrier_id,
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: vec![domain_id],
            projected_qualifications: Vec::new(),
            reference_sources: Vec::new(),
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
            id: id(1),
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            call_formations: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: block,
            blocks: vec![Block::plain(
                block,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: id(1),
                    cleanup_actions: Vec::new(),
                },
            )],
            contract,
        };
        let subject = StructuralArgument {
            place: id(1),
            path: Vec::new(),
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
