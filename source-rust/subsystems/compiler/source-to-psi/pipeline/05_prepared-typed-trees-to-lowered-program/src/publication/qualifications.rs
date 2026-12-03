//! Publish the declared meaning of each qualification once, and intern the
//! complete sets used by lowering. Source handles are construction coordinates;
//! only exact application identities and module-local domain IDs leave this stage.

use semantic_vocabulary::{
    DomainSemanticId, MachineId, ScalarDomainId, ScalarQualificationSetId, ScalarType,
    StructuralDomainId, StructuralTypeId,
};
use terminal_check_tables::program::DomainSource;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{
    NominalDeclarationIdentity, ScalarDomainDeclaration, ScalarDomainPredicate,
    ScalarQualificationCatalog, ScalarQualificationSet, StructuralDomainDeclaration,
    StructuralDomainPredicate, StructuralEstablishmentRoute, StructuralQualificationChange,
    TerminalIdentityTable, TerminalIdentityTableBuilder,
};

use crate::body::{DomainInstance, DomainSet, Policy, Qualification, ValueType};
use crate::{Unserved, refuse};

/// Structural declarations retain the exact source and carrier that produced
/// each row. The qualification owner extends this catalog during lowering.
#[derive(Default)]
pub(crate) struct StructuralDomains {
    pub declarations: Vec<StructuralDomainDeclaration>,
    pub source_bindings: Vec<(DomainInstance, StructuralTypeId, StructuralDomainId)>,
}

pub(crate) fn domain_identity(
    typed: &crate::source_state::TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    instance: DomainInstance,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<terminal_psi::TerminalIdentityIndex, &'static str> {
    let declaration = crate::declare::nominal(typed, sources, instance.declaration, identities)?;
    let exact = identities
        .text(declaration)
        .ok_or("domain application lost its retained declaration identity")?;
    let identity = typed.domain_application_identity(
        instance.declaration,
        instance.identity,
        exact,
        sources,
    )?;
    Ok(identities.intern(&identity))
}

/// Preserve the evaluator's reason at a use that needs the selected plan.
pub(crate) fn explain_policy_refusal(
    policy: &crate::source_state::domain::DomainAccessPolicy,
    mut refusal: terminal_check_tables::Refusal,
) -> terminal_check_tables::Refusal {
    let Err(reason) = policy.plan_without_supply() else {
        return refusal;
    };
    refusal.detail.push_str(": ");
    refusal.detail.push_str(reason);
    refusal
}

/// Publish the complete evaluated rules after callable declarations exist.
/// Binding here uses the same source records and application commitments as
/// normal lowering; the snapshot's descriptive bytes alone grant nothing.
pub(crate) fn publish_access_plans(
    diagnostic: MachineId,
    source: &crate::read::Program<'_>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    let unavailable = |detail| {
        refuse(
            diagnostic,
            Construct::Machine,
            Unserved::Declaration(detail),
        )
    };
    let typed = source.typed;
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let result = (|| {
        let sources = match source_admission::source_identity::toolchain_source_identities(
            typed.symbols.source_files(),
        ) {
            Ok(sources) => sources,
            Err(_) if identities.is_invocation_scoped() => Vec::new(),
            Err(_) => return Err(unavailable("access rules lost their source identity")),
        };
        let domains = source
            .declared_domains
            .iter()
            .filter_map(|declared| {
                let ValueType::Record(carrier, _, _) = declared.carrier else {
                    return None;
                };
                let carrier_qualified = source.records.get(carrier).is_some_and(|record| {
                    record.authored_layout.is_some()
                        || matches!(
                            record.shape,
                            crate::StorageShape::ByteSequence(bytes) if bytes.is_shared_readable_view()
                        )
                });
                Some((
                    declared.instance,
                    carrier,
                    carrier_qualified,
                    declared.schema_source(),
                ))
            })
            .chain(
                source
                    .byte_domains
                    .iter()
                    .map(|declared| (declared.source, declared.carrier, true, None)),
            );
        for (instance, carrier, byte_domain, scope) in domains {
            let definition = source.domain_theory_in_scope(diagnostic, instance, scope)?;
            let Some(policy) = &definition.access_policy else {
                continue;
            };
            // This route publishes ordinary value operations. A domain with
            // pending backing still travels opaquely with no issuer routes.
            let Ok(checked) = policy.plan_without_supply() else {
                continue;
            };
            if !checked.normalized.has_operation_rules()
                && typed
                    .closed_data_definition(definition.target_type)
                    .is_none()
            {
                continue;
            }
            let identity =
                domain_identity(typed, &sources, instance, &mut identities).map_err(unavailable)?;
            let identity = if byte_domain {
                let carrier_identity = module
                    .structural_type(carrier)
                    .ok_or_else(|| unavailable("byte access rules lost their exact carrier"))?
                    .identity;
                crate::lower::places::byte_domain_identity(
                    &mut identities,
                    identity,
                    carrier_identity,
                )
                .map_err(unavailable)?
            } else {
                identity
            };
            let mut matches = module
                .types
                .structural_domains
                .iter_mut()
                .filter(|row| row.identity == identity && row.carrier == carrier);
            let domain = matches
                .next()
                .ok_or_else(|| unavailable("access rules lost their exact declared domain"))?;
            if matches.next().is_some() || domain.access_policy.is_some() {
                return Err(unavailable(
                    "access rules have more than one canonical domain owner",
                ));
            }
            let subject = typed
                .data_application_definition(definition.target_type)
                .or_else(|| typed.closed_data_definition(definition.target_type))
                .ok_or_else(|| unavailable("access rules have no exact subject declaration"))?;
            let authority = crate::source_state::reflection::construction::schema_query_authority(
                typed,
                definition.symbol,
                subject.symbol,
            )
            .map_err(|_| unavailable("access rules lost their original query author"))?;
            if checked.normalized.schema.authority() != &authority {
                return Err(unavailable(
                    "access rules changed their subject query's original visibility",
                ));
            }
            let regions = source.access_plan_regions(
                diagnostic,
                carrier,
                definition.target_type,
                &checked.normalized.schema,
                &mut identities,
            )?;
            let bound = bind_access_plan(
                typed,
                &sources,
                &mut identities,
                &checked.normalized,
                &regions,
                &unavailable,
            )?;
            domain.access_policy = Some(bound);
        }
        Ok(())
    })();
    module.identities = identities.build();
    result
}

fn bind_access_plan(
    typed: &crate::source_state::TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    identities: &mut TerminalIdentityTableBuilder,
    normalized: &access_admission::AccessPlan,
    regions: &[(
        schema_reflection::SchemaNodeHandle,
        Option<Vec<terminal_psi::StructuralPathSegment>>,
    )],
    unavailable: &impl Fn(&'static str) -> terminal_check_tables::Refusal,
) -> Checked<terminal_psi::StructuralDomainAccessPlan> {
    let mut requested = Vec::new();
    requested.extend(normalized.issuance.iter().flatten().cloned());
    for (_, callers) in normalized.readers.iter().chain(&normalized.writers) {
        requested.extend(callers.iter().cloned());
    }
    requested.sort_unstable();
    requested.dedup();
    let bindings = crate::source_state::reflection::construction::callable_description_sources(
        typed, &requested,
    )
    .map_err(|_| unavailable("access caller descriptions lost their exact source applications"))?;
    let mut callers = Vec::with_capacity(bindings.len());
    for (description, selected, _) in bindings {
        let route = crate::declare::access_caller_route(typed, sources, &selected, identities)
            .map_err(unavailable)?;
        callers.push((description.clone(), route));
    }
    callers.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    normalized.clone().try_bind(
        |node| {
            regions
                .binary_search_by_key(&node, |(node, _)| *node)
                .map(|index| regions[index].clone())
                .map_err(|_| unavailable("access rule has no exact canonical region"))
        },
        |description| {
            callers
                .binary_search_by(|(candidate, _)| candidate.cmp(&description))
                .map(|index| callers[index].clone())
                .map_err(|_| unavailable("access rule has no complete canonical caller"))
        },
    )
}

#[derive(Default)]
pub(crate) struct Qualifications {
    pub catalog: ScalarQualificationCatalog,
    pub identities: TerminalIdentityTableBuilder,
    pub domain_sources: arena::IdTable<DomainSemanticId, DomainSource>,
    last_semantic_domain: u64,
    domains: Vec<(DomainInstance, ScalarDomainId)>,
    policies: Vec<(ScalarType, Policy, ScalarDomainId)>,
    issuers: Vec<(MachineId, ScalarDomainId, u32)>,
    /// The module's structural domain catalog, in identity order.
    pub structural: Vec<StructuralDomainDeclaration>,
    /// Each used record domain by its declaration, and its catalog identity.
    structural_domains: Vec<(DomainInstance, StructuralTypeId, StructuralDomainId)>,
    structural_issuers: Vec<(MachineId, StructuralDomainId, u32)>,
    /// Explicit structural casts, in machine and edge order.
    pub structural_changes: Vec<StructuralQualificationChange>,
}

struct EstablishmentRoutes {
    routes: Vec<StructuralEstablishmentRoute>,
    issuers: Vec<(MachineId, u32)>,
}

/// A domain's issuer restriction in canonical order, and each body that may
/// issue through it with the ordinal of its route there. `None` is no
/// restriction; `Some` of nothing permits nobody. One builder serves both
/// domain families, so a scalar and a record domain written the same way
/// have the same routes.
fn establishment_routes(
    typed: &crate::source_state::TypedTrees,
    source: &crate::read::Program<'_>,
    sources: &[(source_text::SourceId, [u8; 32])],
    builder: &mut TerminalIdentityTableBuilder,
    definition: &crate::source_state::domain::DomainDefinition,
    unavailable: &impl Fn(&'static str) -> terminal_check_tables::Refusal,
) -> Checked<Option<EstablishmentRoutes>> {
    let routes = match definition.issuance() {
        crate::source_state::domain::DomainIssuance::Unrestricted => return Ok(None),
        crate::source_state::domain::DomainIssuance::Planned(policy) => {
            return Err(explain_policy_refusal(
                policy,
                unavailable("domain access plan has no closed issuance declaration"),
            ));
        }
        crate::source_state::domain::DomainIssuance::Only(routes) => routes,
    };
    let mut retained = Vec::with_capacity(routes.len());
    let mut issuers = Vec::new();
    for route in routes {
        let ordinal = u32::try_from(retained.len())
            .map_err(|_| unavailable("domain issuer ordinal overflow"))?;
        match route {
            source_declarations::DomainEstablishmentRoute::ExactMachine { machine } => {
                for (body, symbol) in source.symbols.iter() {
                    // The checked callable declaration names this same template
                    // for a specialization. A nested body has its own template.
                    if symbol == machine
                        || typed
                            .executable_application_template(*symbol)
                            .map_err(unavailable)?
                            == Some(*machine)
                    {
                        issuers.push((body, ordinal));
                    }
                }
                let declaration = crate::declare::semantic_identity(typed, *machine, builder)
                    .map_err(unavailable)?;
                let machine = typed
                    .machine_by_symbol(*machine)
                    .ok_or_else(|| unavailable("domain issuer has no declaration"))?;
                let callable = typed
                    .machine_callable_identity_text(machine)
                    .filter(|text| !text.is_empty())
                    .ok_or_else(|| unavailable("domain issuer has no callable identity"))?;
                retained.push(StructuralEstablishmentRoute::ExactMachine {
                    declaration: NominalDeclarationIdentity::new(declaration),
                    machine_identity: builder.intern(&callable),
                });
            }
            source_declarations::DomainEstablishmentRoute::CheckedRequirement {
                trait_definition,
                requirement,
            }
            | source_declarations::DomainEstablishmentRoute::BoundaryRequirement {
                boundary_trait: trait_definition,
                requirement,
            } => {
                let boundary = matches!(
                    route,
                    source_declarations::DomainEstablishmentRoute::BoundaryRequirement { .. }
                );
                let (owner, declared) = typed
                    .trait_machine_signature(*requirement)
                    .filter(|(owner, _)| {
                        owner.symbol == *trait_definition && owner.is_boundary == boundary
                    })
                    .ok_or_else(|| {
                        unavailable("domain route lost its exact requirement declaration")
                    })?;
                let callable = typed.trait_requirement_callable_identity_text(owner, declared);
                if callable.is_empty() {
                    return Err(unavailable("domain requirement has no callable identity"));
                }
                let declaration = NominalDeclarationIdentity::new(
                    crate::declare::nominal(typed, sources, *requirement, builder)
                        .map_err(unavailable)?,
                );
                let requirement_identity = builder.intern(&callable);
                if boundary {
                    for row in &source.supplied {
                        let req_template = typed
                            .closed_requirement_application(row.requirement)
                            .map_or(row.requirement, |closed| closed.template);
                        if req_template == *requirement {
                            issuers.push((row.machine, ordinal));
                        }
                    }
                    if let Some((witness_machine, witness_req)) =
                        source.witness_boundary_requirement
                    {
                        let req_template = typed
                            .closed_requirement_application(witness_req)
                            .map_or(witness_req, |closed| closed.template);
                        if req_template == *requirement
                            && !issuers
                                .iter()
                                .any(|(existing, _)| *existing == witness_machine)
                        {
                            issuers.push((witness_machine, ordinal));
                        }
                    }
                    for (body, symbol) in source.symbols.iter() {
                        let template = typed
                            .executable_application_template(*symbol)
                            .map_err(unavailable)?
                            .unwrap_or(*symbol);
                        if typed.machine_by_symbol(template).is_some_and(|machine| {
                            typed
                                .machine_trait_conformances(machine)
                                .iter()
                                .any(|edge| {
                                    edge.symbol == *trait_definition
                                        && edge.requirement_symbol == *requirement
                                })
                        }) && !issuers.iter().any(|(existing, _)| *existing == body)
                        {
                            issuers.push((body, ordinal));
                        }
                    }
                    retained.push(StructuralEstablishmentRoute::BoundaryRequirement {
                        declaration,
                        requirement_identity,
                    });
                } else {
                    for (body, symbol) in source.symbols.iter() {
                        let template = typed
                            .executable_application_template(*symbol)
                            .map_err(unavailable)?
                            .unwrap_or(*symbol);
                        let realizes = typed.machine_by_symbol(template).is_some_and(|machine| {
                            typed
                                .machine_trait_conformances(machine)
                                .iter()
                                .any(|edge| {
                                    edge.symbol == *trait_definition
                                        && edge.requirement_symbol == *requirement
                                })
                        }) || typed
                            .owned_conformance_realization(template)
                            .is_some_and(|(_, row)| {
                                row.declaring_trait == *trait_definition
                                    && row.requirement == *requirement
                            });
                        if realizes {
                            issuers.push((body, ordinal));
                        }
                    }
                    retained.push(StructuralEstablishmentRoute::CheckedRequirement {
                        declaration,
                        requirement_identity,
                    });
                }
            }
        }
    }
    let mut ordered: Vec<_> = retained.into_iter().enumerate().collect();
    ordered.sort_unstable_by(|(_, left), (_, right)| left.cmp(right));
    if ordered.windows(2).any(|pair| pair[0].1 == pair[1].1) {
        return Err(unavailable("domain repeats an establishment route"));
    }
    for (_, ordinal) in &mut issuers {
        *ordinal = u32::try_from(
            ordered
                .iter()
                .position(|(original, _)| *original == *ordinal as usize)
                .ok_or_else(|| unavailable("domain issuer order lost its route"))?,
        )
        .map_err(|_| unavailable("domain issuer ordinal overflow"))?;
    }
    Ok(Some(EstablishmentRoutes {
        routes: ordered.into_iter().map(|(_, route)| route).collect(),
        issuers,
    }))
}

impl Qualifications {
    pub(crate) fn scalar_domain_id(&self, instance: DomainInstance) -> Option<ScalarDomainId> {
        self.domains
            .iter()
            .find(|(declared, _)| *declared == instance)
            .map(|(_, id)| *id)
    }

    /// The module identity assigned to this domain application on its exact carrier.
    pub(crate) fn structural_domain_id(
        &self,
        instance: DomainInstance,
        carrier: StructuralTypeId,
    ) -> Option<StructuralDomainId> {
        self.structural_domains
            .iter()
            .find(|(declared, actual, _)| *declared == instance && *actual == carrier)
            .map(|(_, _, id)| *id)
    }

    fn semantic_domain_on(
        &self,
        carrier: ValueType,
        instance: DomainInstance,
    ) -> Option<DomainSemanticId> {
        match carrier {
            ValueType::Scalar(carrier, _) => self
                .domains
                .iter()
                .filter(|(source, _)| *source == instance)
                .find_map(|(_, id)| {
                    self.catalog
                        .domains
                        .iter()
                        .find(|row| row.id == *id && row.carrier == carrier)
                })
                .map(|row| row.semantic_domain),
            ValueType::Record(carrier, ..) => {
                let id = self.structural_domain_id(instance, carrier)?;
                self.structural
                    .iter()
                    .find(|row| row.id == id)
                    .map(|row| row.semantic_domain)
            }
            ValueType::Rigid(_) => None,
        }
    }

    pub fn runtime_membership(
        &self,
        machine: MachineId,
        membership: &crate::body::RuntimeMembership,
    ) -> Checked<terminal_psi::RuntimeDomainMembership> {
        use crate::body::RuntimeMembershipSubject;
        let unavailable = |what| refuse(machine, Construct::Machine, Unserved::Contract(what));
        Ok(match &membership.subject {
            RuntimeMembershipSubject::Scalar(subject) => {
                let domain = self.scalar_domain_id(membership.domain).ok_or_else(|| {
                    unavailable("runtime scalar membership lost its exact domain")
                })?;
                terminal_psi::RuntimeDomainMembership::Scalar {
                    subject: subject.clone(),
                    domain,
                }
            }
            RuntimeMembershipSubject::Structural {
                root,
                path,
                version,
                carrier,
            } => {
                let domain = self
                    .structural_domain_id(membership.domain, *carrier)
                    .ok_or_else(|| {
                        unavailable(
                            "runtime structural membership lost its exact domain and carrier",
                        )
                    })?;
                terminal_psi::RuntimeDomainMembership::Structural {
                    root: *root,
                    path: path.clone(),
                    version: *version,
                    domain,
                }
            }
        })
    }

    pub fn declare(
        diagnostic: MachineId,
        source: Option<&crate::read::Program<'_>>,
        identities: TerminalIdentityTable,
        structural: StructuralDomains,
        plain_primitives: &[(ScalarType, StructuralTypeId)],
    ) -> Checked<Self> {
        let mut result = Self {
            identities: identities.into_builder(),
            last_semantic_domain: structural
                .declarations
                .iter()
                .map(|domain| domain.semantic_domain.get())
                .max()
                .unwrap_or(0),
            structural: structural.declarations,
            structural_domains: structural.source_bindings,
            ..Self::default()
        };
        let Some(source) = source else {
            return Ok(result);
        };
        let typed = source.typed;
        let sources = match source_admission::source_identity::toolchain_source_identities(
            typed.symbols.source_files(),
        ) {
            Ok(sources) => sources,
            // An invocation-local identity is not a portable claim about
            // anonymous source. `nominal` retains that exact local scope.
            Err(_) if result.identities.is_invocation_scoped() => Vec::new(),
            Err(detail) => {
                return Err(terminal_check_tables::Refusal {
                    reason: terminal_check_tables::RefusalReason::Unsupported,
                    site: terminal_check_tables::RefusalSite::Machine(
                        diagnostic,
                        Construct::Machine,
                    ),
                    source_span: None,
                    detail: format!("scalar domain source identity: {detail}"),
                    obligation: None,
                });
            }
        };
        let unavailable = |detail| {
            refuse(
                diagnostic,
                Construct::Machine,
                Unserved::Declaration(detail),
            )
        };
        // The same logical domain can be displayed by several descriptor
        // carriers. Prepare its semantic ID once; each carrier still retains
        // its own declaration and must pass the existing theory comparison.
        let mut structural_instances: Vec<_> = source
            .declared_domains
            .iter()
            .filter(|declared| matches!(declared.carrier, ValueType::Record(..)))
            .map(|declared| declared.instance.coordinates())
            .collect();
        structural_instances.sort_unstable();
        structural_instances.dedup();
        let mut structural_semantics: Vec<_> = structural_instances
            .into_iter()
            .map(|instance| (instance, None))
            .collect();
        // Byte descriptor carriers can already own a domain before the other
        // declarations are lowered. Keep that exact application as well.
        let mut applications = result
            .structural_domains
            .iter()
            .map(|&(application, _, id)| {
                let row = result
                    .structural
                    .binary_search_by_key(&id, |row| row.id)
                    .map_err(|_| unavailable("byte domain lost its declaration"))?;
                Ok((result.structural[row].semantic_domain, application))
            })
            .collect::<Checked<Vec<_>>>()?;
        applications.sort_unstable_by_key(|(id, _)| *id);
        applications.dedup();

        for declared in &source.declared_domains {
            let symbol = declared.instance;
            // The reader visits the declaration's applied carrier before adding
            // the declaration itself, including domains supplied by an alias.
            let mut required_memberships = declared
                .required_memberships
                .members()
                .map(|required| {
                    result
                        .semantic_domain_on(declared.carrier, required)
                        .ok_or_else(|| unavailable("domain carrier lost a required membership"))
                })
                .collect::<Checked<Vec<_>>>()?;
            required_memberships.sort_unstable();
            let carrier = match declared.carrier {
                ValueType::Scalar(carrier, _) => carrier,
                ValueType::Record(_, _, _) => {
                    let position = structural_semantics
                        .binary_search_by_key(&symbol.coordinates(), |(instance, _)| *instance)
                        .map_err(|_| {
                            unavailable("structural domain lost its prepared semantic identity")
                        })?;
                    let semantic_domain = match structural_semantics[position].1 {
                        Some(id) => id,
                        None => {
                            let id = result.next_semantic_domain(&unavailable)?;
                            structural_semantics[position].1 = Some(id);
                            applications.push((id, symbol));
                            id
                        }
                    };
                    result.declare_structural(
                        diagnostic,
                        source,
                        &sources,
                        declared,
                        semantic_domain,
                        required_memberships,
                    )?;
                    continue;
                }
                ValueType::Rigid(_) => {
                    return Err(unavailable("domain retains an unresolved carrier"));
                }
            };
            let semantic_domain = result.next_semantic_domain(&unavailable)?;
            applications.push((semantic_domain, symbol));
            let builder = &mut result.identities;
            let id = ScalarDomainId::new(result.catalog.domains.len() as u64 + 1)
                .ok_or_else(|| unavailable("scalar domain identity overflow"))?;
            let definition =
                source.domain_theory_in_scope(diagnostic, symbol, declared.schema_source())?;
            let access_policy = match definition
                .access_policy
                .as_ref()
                .and_then(|policy| policy.plan_without_supply().ok())
            {
                Some(checked) if checked.normalized.has_operation_rules() => {
                    let subject =
                        crate::source_state::reflection::construction::schema_subject_symbol(
                            typed,
                            definition.target_type,
                        )
                        .map_err(|_| {
                            unavailable("access rules have no exact subject declaration")
                        })?;
                    let authority =
                        crate::source_state::reflection::construction::schema_query_authority(
                            typed,
                            definition.symbol,
                            subject,
                        )
                        .map_err(|_| {
                            unavailable("access rules lost their original query author")
                        })?;
                    if checked.normalized.schema.authority() != &authority {
                        return Err(unavailable(
                            "access rules changed their subject query's original visibility",
                        ));
                    }
                    let regions = vec![(checked.normalized.schema.root(), Some(Vec::new()))];
                    Some(bind_access_plan(
                        typed,
                        &sources,
                        builder,
                        &checked.normalized,
                        &regions,
                        &unavailable,
                    )?)
                }
                _ => None,
            };
            let identity =
                domain_identity(typed, &sources, symbol, builder).map_err(unavailable)?;
            let mut predicate =
                declared
                    .predicate
                    .clone()
                    .map(|proposition| ScalarDomainPredicate {
                        subject: semantic_vocabulary::ValueId::new(1).expect("one is a subject"),
                        proposition,
                    });
            let (establishment_routes, scalar_issuers) = match establishment_routes(
                typed,
                source,
                &sources,
                builder,
                definition,
                &unavailable,
            )? {
                None => (None, Vec::new()),
                Some(EstablishmentRoutes { routes, issuers }) => {
                    result
                        .issuers
                        .extend(issuers.iter().map(|&(body, ordinal)| (body, id, ordinal)));
                    (Some(routes), issuers)
                }
            };
            if predicate.is_none()
                && (establishment_routes
                    .as_ref()
                    .is_some_and(|routes| !routes.is_empty())
                    || (declared.complete_predicate_theory && !required_memberships.is_empty()))
            {
                predicate = Some(ScalarDomainPredicate {
                    subject: semantic_vocabulary::ValueId::new(1).expect("one is a subject"),
                    proposition: semantic_vocabulary::Proposition::Truth,
                });
            }
            let primitive_predicate = if let Some(scalar_predicate) = &predicate {
                let subject = crate::body::self_place()
                    .ok_or_else(|| unavailable("primitive domain subject identity"))?;
                if scalar_predicate.proposition == semantic_vocabulary::Proposition::Truth {
                    Some(StructuralDomainPredicate {
                        subject,
                        proposition: semantic_vocabulary::Proposition::Truth,
                    })
                } else if matches!(carrier, ScalarType::Callable(_)) {
                    None
                } else {
                    let proposition = terminal_semantics::lift_scalar_predicate_to_primitive_place(
                        carrier,
                        scalar_predicate.subject,
                        subject,
                        &scalar_predicate.proposition,
                    )
                    .map_err(&unavailable)?;
                    Some(StructuralDomainPredicate {
                        subject,
                        proposition,
                    })
                }
            } else if declared.complete_predicate_theory {
                Some(StructuralDomainPredicate {
                    subject: crate::body::self_place()
                        .ok_or_else(|| unavailable("primitive domain subject identity"))?,
                    proposition: semantic_vocabulary::Proposition::Truth,
                })
            } else {
                None
            };
            let subject_identity = if plain_primitives.iter().any(|&(c, _)| c == carrier) {
                let text = typed.normalized_type_identity_text(definition.target_type);
                if text.is_empty() {
                    return Err(unavailable("scalar domain lost its subject type identity"));
                }
                Some(result.identities.intern(&text))
            } else {
                None
            };
            result.catalog.domains.push(ScalarDomainDeclaration {
                required_memberships: Some(required_memberships.clone()),
                predicate,
                id,
                semantic_domain,
                identity,
                carrier,
                establishment_routes: establishment_routes.clone(),
                access_policy: access_policy.clone(),
            });
            result.domains.push((symbol, id));
            for &(primitive_scalar, primitive_carrier) in plain_primitives {
                if primitive_scalar != carrier {
                    continue;
                }
                let struct_id = StructuralDomainId::new(result.structural.len() as u64 + 1)
                    .ok_or_else(|| unavailable("primitive domain identity overflow"))?;
                result.structural_issuers.extend(
                    scalar_issuers
                        .iter()
                        .map(|&(body, ordinal)| (body, struct_id, ordinal)),
                );
                result.structural.push(StructuralDomainDeclaration {
                    subject_identity: subject_identity
                        .expect("primitive carrier subject identity was interned"),
                    access_policy: access_policy.clone(),
                    required_memberships: Some(required_memberships.clone()),
                    complete_predicate_theory: declared.complete_predicate_theory,
                    predicate: primitive_predicate.clone(),
                    id: struct_id,
                    semantic_domain,
                    identity,
                    carrier: primitive_carrier,
                    content_projection: None,
                    byte_predicate: None,
                    establishment_routes: establishment_routes.clone(),
                });
                result
                    .structural_domains
                    .push((symbol, primitive_carrier, struct_id));
            }
        }
        // An addressable `PrimitiveScalar` storage home carries the same scalar
        // domains as the SSA values stored in it. Publish a matching structural
        // domain mirror on each qualified primitive carrier so `EstablishPrimitiveLocal`
        // and primitive storage checks see the exact same theory, routes and
        // access policy.
        for (carrier, record) in source.records.iter() {
            let crate::StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } = record.shape
            else {
                continue;
            };
            if qualification.domains.is_empty() {
                continue;
            }
            let carrier_identity = result.identities.intern(&record.identity);
            let mut needed = Vec::new();
            for symbol in qualification.domains.members() {
                let Some(scalar_id) = result.scalar_domain_id(symbol) else {
                    return Err(unavailable(
                        "primitive scalar storage lost its scalar domain declaration",
                    ));
                };
                let scalar_row = result
                    .catalog
                    .domains
                    .iter()
                    .find(|row| row.id == scalar_id)
                    .ok_or_else(|| {
                        unavailable("primitive scalar storage lost its scalar domain row")
                    })?;
                let closure = scalar_row
                    .required_domain_closure(&result.catalog.domains)
                    .ok_or_else(|| {
                        unavailable("primitive scalar storage lost its required domain closure")
                    })?;
                for node in closure {
                    if !needed.contains(&node.id) {
                        needed.push(node.id);
                    }
                }
            }
            for scalar_id in needed {
                let scalar_row = result
                    .catalog
                    .domains
                    .iter()
                    .find(|row| row.id == scalar_id)
                    .cloned()
                    .ok_or_else(|| {
                        unavailable("primitive scalar storage lost its scalar domain row")
                    })?;
                if scalar_row.carrier != scalar_type {
                    return Err(unavailable(
                        "primitive scalar storage has a different scalar carrier",
                    ));
                }
                if result.structural.iter().any(|row| {
                    row.carrier == carrier && row.semantic_domain == scalar_row.semantic_domain
                }) {
                    continue;
                }
                let id = StructuralDomainId::new(result.structural.len() as u64 + 1)
                    .ok_or_else(|| unavailable("primitive scalar domain identity overflow"))?;
                let identity = crate::lower::places::byte_domain_identity(
                    &mut result.identities,
                    scalar_row.identity,
                    carrier_identity,
                )
                .map_err(unavailable)?;
                let subject = crate::body::self_place()
                    .ok_or_else(|| unavailable("primitive scalar domain subject identity"))?;
                let proposition = match &scalar_row.predicate {
                    Some(predicate) => {
                        terminal_semantics::lift_scalar_predicate_to_primitive_place(
                            scalar_type,
                            predicate.subject,
                            subject,
                            &predicate.proposition,
                        )
                        .map_err(|_| {
                            unavailable("primitive scalar domain predicate could not be lifted")
                        })?
                    }
                    None if scalar_row.establishment_routes.is_none()
                        && scalar_row.has_no_required_memberships() =>
                    {
                        semantic_vocabulary::Proposition::Truth
                    }
                    None => {
                        return Err(unavailable(
                            "primitive scalar domain has no complete predicate theory",
                        ));
                    }
                };
                result.structural.push(StructuralDomainDeclaration {
                    subject_identity: carrier_identity,
                    access_policy: scalar_row.access_policy.clone(),
                    required_memberships: scalar_row.required_memberships.clone(),
                    complete_predicate_theory: true,
                    predicate: Some(StructuralDomainPredicate {
                        subject,
                        proposition,
                    }),
                    id,
                    semantic_domain: scalar_row.semantic_domain,
                    identity,
                    carrier,
                    content_projection: None,
                    byte_predicate: None,
                    establishment_routes: scalar_row.establishment_routes.clone(),
                });
                if let Some(instance) = result
                    .domains
                    .iter()
                    .find(|(_, declared)| *declared == scalar_id)
                    .map(|(instance, _)| *instance)
                {
                    result.structural_domains.push((instance, carrier, id));
                }
                let mirrored_issuers: Vec<_> = result
                    .issuers
                    .iter()
                    .filter(|(_, declared, _)| *declared == scalar_id)
                    .map(|(body, _, ordinal)| (*body, id, *ordinal))
                    .collect();
                result.structural_issuers.extend(mirrored_issuers);
            }
        }
        result.domain_sources =
            arena::IdTable::from_rows(applications.into_iter().map(|(id, application)| {
                (
                    id,
                    DomainSource {
                        application,
                        label: source.domain_named(application),
                    },
                )
            }))
            .map_err(|_| unavailable("domain source identities are not dense"))?;
        Ok(result)
    }

    fn next_semantic_domain(
        &mut self,
        unavailable: &impl Fn(&'static str) -> terminal_check_tables::Refusal,
    ) -> Checked<DomainSemanticId> {
        self.last_semantic_domain = self
            .last_semantic_domain
            .checked_add(1)
            .ok_or_else(|| unavailable("semantic domain identity overflow"))?;
        DomainSemanticId::new(self.last_semantic_domain)
            .ok_or_else(|| unavailable("semantic domain identity overflow"))
    }

    /// A cast's predicate/issuer completion and a result's forwarding retain
    /// their exact values and edges. The checker judges them against the
    /// declared theory and actual callable, independently of the reader.
    pub fn complete(
        &mut self,
        machine: &terminal_psi::TerminalMachine,
        coercions_start: usize,
    ) -> Checked<()> {
        use terminal_psi::{
            ScalarReturnOrigin, ScalarReturnQualification, ScalarReturnSite, Terminator,
        };
        let mut returns = Vec::new();
        let mut values: Vec<_> =
            terminal_semantics::scalar_qualifications::values(machine).collect();
        values.sort_unstable_by_key(|value| value.id);
        let value = |id| {
            values
                .binary_search_by_key(&id, |value| value.id)
                .ok()
                .map(|index| values[index])
        };
        let coercions = self
            .catalog
            .coercions
            .get(coercions_start..)
            .ok_or_else(|| {
                refuse(
                    machine.id,
                    Construct::Machine,
                    Unserved::Type("qualification slice is outside its producer"),
                )
            })?;
        for coercion in coercions {
            if coercion.machine != machine.id {
                return Err(refuse(
                    machine.id,
                    Construct::Edge(coercion.edge),
                    Unserved::Type("qualification slice contains another machine"),
                ));
            }
            let source = value(coercion.source).ok_or_else(|| {
                refuse(
                    machine.id,
                    Construct::Edge(coercion.edge),
                    Unserved::Type("qualification source"),
                )
            })?;
            let destination = value(coercion.destination).ok_or_else(|| {
                refuse(
                    machine.id,
                    Construct::Edge(coercion.edge),
                    Unserved::Type("qualification destination"),
                )
            })?;
            let before = self.members(machine.id, source.qualifications)?;
            for id in self
                .members(machine.id, destination.qualifications)?
                .iter()
                .filter(|id| !before.contains(id))
            {
                let domain = self
                    .catalog
                    .domains
                    .iter()
                    .find(|domain| domain.id == *id)
                    .ok_or_else(|| {
                        refuse(
                            machine.id,
                            Construct::Edge(coercion.edge),
                            Unserved::Type("qualification domain"),
                        )
                    })?;
                let origin = if domain.establishment_routes.is_some() {
                    match self
                        .issuers
                        .iter()
                        .find(|(issuer, declared, _)| *issuer == machine.id && *declared == *id)
                        .map(|(_, _, route)| *route)
                    {
                        Some(route) => ScalarReturnOrigin::Established { route },
                        None => ScalarReturnOrigin::Forwarded,
                    }
                } else if domain.predicate.is_some() {
                    ScalarReturnOrigin::Proved
                } else {
                    ScalarReturnOrigin::Vacuous
                };
                returns.push(ScalarReturnQualification {
                    site: ScalarReturnSite::Completion {
                        argument_ordinal: coercion.argument_ordinal,
                    },
                    machine: machine.id,
                    edge: coercion.edge,
                    source: source.id,
                    result: destination.id,
                    domain: *id,
                    origins: vec![origin],
                });
            }
        }
        if let Some(result) = machine.result.scalar_ref() {
            for domain in
                self.catalog
                    .sets
                    .iter()
                    .filter(|set| set.id == result.qualifications)
                    .flat_map(|set| &set.domains)
                    .filter(|id| {
                        self.catalog.domains.iter().any(|domain| {
                            domain.id == **id && domain.establishment_routes.is_some()
                        })
                    })
            {
                for block in &machine.blocks {
                    if let Terminator::Return { edge, value, .. } = block.terminator {
                        returns.push(ScalarReturnQualification {
                            site: ScalarReturnSite::NormalExit,
                            machine: machine.id,
                            edge,
                            source: value,
                            result: result.id,
                            domain: *domain,
                            origins: vec![ScalarReturnOrigin::Forwarded],
                        });
                    }
                }
            }
        }
        returns.sort_unstable_by_key(|row| (row.machine, row.edge, row.domain));
        self.catalog.returns.extend(returns);
        Ok(())
    }

    /// Retain the generic predicate over the domain's own carrier for
    /// declaration formation. Field sites separately prove the same clauses
    /// at their declared storage paths (`RecordType::requires`).
    fn declare_structural(
        &mut self,
        diagnostic: MachineId,
        source: &crate::read::Program<'_>,
        sources: &[(source_text::SourceId, [u8; 32])],
        declared: &crate::read::DeclaredDomain,
        semantic_domain: DomainSemanticId,
        required_memberships: Vec<DomainSemanticId>,
    ) -> Checked<()> {
        let typed = source.typed;
        let unavailable = |detail| {
            refuse(
                diagnostic,
                Construct::Machine,
                Unserved::Declaration(detail),
            )
        };
        let symbol = declared.instance;
        let ValueType::Record(carrier, _, _) = declared.carrier else {
            return Err(unavailable("structural domain has a nonstructural carrier"));
        };
        let definition =
            source.domain_theory_in_scope(diagnostic, symbol, declared.schema_source())?;
        // A complete empty theory has an explicit Truth predicate in the
        // saved representation. None continues to mean unavailable theory.
        let predicate = declared
            .predicate
            .clone()
            .or_else(|| {
                declared
                    .complete_predicate_theory
                    .then_some(semantic_vocabulary::Proposition::Truth)
            })
            .map(|proposition| {
                Ok::<_, terminal_check_tables::Refusal>(StructuralDomainPredicate {
                    subject: crate::body::self_place()
                        .ok_or_else(|| unavailable("record domain subject identity"))?,
                    proposition,
                })
            })
            .transpose()?;
        let id = StructuralDomainId::new(self.structural.len() as u64 + 1)
            .ok_or_else(|| unavailable("record domain identity overflow"))?;
        let identity =
            domain_identity(typed, sources, symbol, &mut self.identities).map_err(unavailable)?;
        let identity = if source.records.get(carrier).is_some_and(|record| {
            record.authored_layout.is_some()
                || matches!(
                    record.shape,
                    crate::StorageShape::ByteSequence(bytes) if bytes.is_shared_readable_view()
                )
        }) {
            let carrier_identity = self.identities.intern(
                &source
                    .records
                    .get(carrier)
                    .ok_or_else(|| unavailable("domain lost its descriptor carrier"))?
                    .identity,
            );
            crate::lower::places::byte_domain_identity(
                &mut self.identities,
                identity,
                carrier_identity,
            )
            .map_err(unavailable)?
        } else {
            identity
        };
        // A governed domain's access plan decides who may issue it. An
        // evaluated plan reads as its routes below; a plan nobody has run
        // shows no machine to be an issuer, so the lowered form permits
        // nobody. Its values still pass whole through formals, results and
        // fields.
        let planned = matches!(
            definition.issuance(),
            crate::source_state::domain::DomainIssuance::Planned(_)
        );
        let establishment_routes = if planned {
            Some(Vec::new())
        } else {
            match establishment_routes(
                typed,
                source,
                sources,
                &mut self.identities,
                definition,
                &unavailable,
            )? {
                None => None,
                Some(EstablishmentRoutes { routes, issuers }) => {
                    self.structural_issuers.extend(
                        issuers
                            .into_iter()
                            .map(|(body, ordinal)| (body, id, ordinal)),
                    );
                    Some(routes)
                }
            }
        };
        let subject_owner = typed
            .closed_data_definition(definition.target_type)
            .map_or(definition.symbol, |subject| subject.symbol);
        let subject_identity = crate::source_state::reflection::construction::schema_type_identity(
            typed,
            definition.target_type,
            subject_owner,
        )
        .map_err(|_| unavailable("domain lost its exact selected subject application"))?;
        self.structural.push(StructuralDomainDeclaration {
            subject_identity: self.identities.intern(&subject_identity),
            access_policy: None,
            required_memberships: Some(required_memberships),
            complete_predicate_theory: declared.complete_predicate_theory,
            predicate,
            id,
            semantic_domain,
            identity,
            carrier,
            content_projection: declared
                .content_projection
                .as_ref()
                .map(|projection| {
                    let domain = semantic_vocabulary::ContentDomainId::new(semantic_domain.get())
                        .ok_or_else(|| {
                        unavailable("content projection lost its semantic domain")
                    })?;
                    Ok(terminal_psi::StructuralContentProjection {
                        identity: semantic_vocabulary::ContentProjectionIdentity {
                            domain,
                            projection_report_fingerprint: projection
                                .expression
                                .report_fingerprint(&projection.algebra),
                        },
                        algebra: projection.algebra.clone(),
                        expression: projection.expression.clone(),
                    })
                })
                .transpose()?,
            byte_predicate: None,
            establishment_routes,
        });
        self.structural_domains.push((symbol, carrier, id));
        Ok(())
    }

    /// The whole-value domains a record type carries, sorted. A policy has no
    /// meaning on a record.
    pub fn structural(
        &self,
        machine: MachineId,
        carrier: StructuralTypeId,
        qualification: Qualification,
    ) -> Checked<Vec<StructuralDomainId>> {
        let unavailable = |detail| refuse(machine, Construct::Machine, Unserved::Type(detail));
        if qualification.policy.is_some() {
            return Err(unavailable("arithmetic policy on a data type"));
        }
        let mut domains = Vec::with_capacity(DomainSet::CAPACITY);
        for symbol in qualification.domains.members() {
            let id = self.structural_domain_id(symbol, carrier).ok_or_else(|| {
                unavailable("data qualification has no retained domain declaration")
            })?;
            if self
                .structural
                .iter()
                .find(|domain| domain.id == id)
                .is_none_or(|domain| domain.carrier != carrier)
            {
                return Err(unavailable("data qualification has another carrier"));
            }
            domains.push(id);
        }
        domains.sort_unstable();
        Ok(domains)
    }

    /// The establishment row `machine` owes for each routed domain a cast in
    /// it adds: the route it issues by. A route-free domain needs none.
    pub fn structural_establishments(
        &self,
        machine: MachineId,
        added: &[StructuralDomainId],
    ) -> Checked<Vec<terminal_psi::ResultQualificationEstablishment>> {
        let mut rows = Vec::new();
        for id in added {
            let routed = self
                .structural
                .iter()
                .find(|domain| domain.id == *id)
                .is_some_and(|domain| domain.establishment_routes.is_some());
            if !routed {
                continue;
            }
            let Some(route) = self
                .structural_issuers
                .iter()
                .find(|(issuer, domain, _)| *issuer == machine && *domain == *id)
                .map(|(_, _, route)| *route)
            else {
                // An absent issuer row claims no new authority. The receiver
                // must prove an existing fact on this cast's exact source.
                continue;
            };
            rows.push(terminal_psi::ResultQualificationEstablishment { domain: *id, route });
        }
        rows.sort_unstable();
        Ok(rows)
    }

    pub fn members(
        &self,
        machine: MachineId,
        set: ScalarQualificationSetId,
    ) -> Checked<&[ScalarDomainId]> {
        if set.is_empty() {
            return Ok(&[]);
        }
        self.catalog
            .sets
            .iter()
            .find(|row| row.id == set)
            .map(|row| row.domains.as_slice())
            .ok_or_else(|| {
                refuse(
                    machine,
                    Construct::Machine,
                    Unserved::Type("scalar qualification set has no declaration"),
                )
            })
    }

    fn resolve_scalar_domains(
        &self,
        machine: MachineId,
        carrier: ScalarType,
        qualification: Qualification,
    ) -> Checked<Vec<ScalarDomainId>> {
        let unavailable = |detail| refuse(machine, Construct::Machine, Unserved::Type(detail));
        let mut domains = Vec::with_capacity(DomainSet::CAPACITY);
        for symbol in qualification.domains.members() {
            let id = self
                .domains
                .iter()
                .find(|(declared, _)| *declared == symbol)
                .map(|(_, id)| *id)
                .ok_or_else(|| {
                    unavailable("scalar qualification has no retained domain declaration")
                })?;
            if self
                .catalog
                .domains
                .iter()
                .find(|domain| domain.id == id)
                .is_none_or(|domain| domain.carrier != carrier)
            {
                return Err(unavailable("scalar qualification has another carrier"));
            }
            domains.push(id);
        }
        if qualification.policy.is_some() && !matches!(carrier, ScalarType::Integer(_)) {
            return Err(unavailable("arithmetic policy on a noninteger carrier"));
        }
        domains.sort_unstable();
        Ok(domains)
    }

    pub(crate) fn scalar_sets_differ(
        &self,
        machine: MachineId,
        carrier: ScalarType,
        original: Qualification,
        updated: Qualification,
    ) -> Checked<bool> {
        let before = if original.is_none() {
            Vec::new()
        } else {
            self.resolve_scalar_domains(machine, carrier, original)?
        };
        let after = if updated.is_none() {
            Vec::new()
        } else {
            self.resolve_scalar_domains(machine, carrier, updated)?
        };
        Ok(original.policy != updated.policy || before != after)
    }

    pub fn scalar(
        &mut self,
        machine: MachineId,
        carrier: ScalarType,
        qualification: Qualification,
    ) -> Checked<ScalarQualificationSetId> {
        let unavailable = |detail| refuse(machine, Construct::Machine, Unserved::Type(detail));
        if qualification.is_none() {
            return Ok(ScalarQualificationSetId::ZERO);
        }
        let mut domains = Vec::with_capacity(DomainSet::CAPACITY + 1);
        for symbol in qualification.domains.members() {
            let id = self
                .domains
                .iter()
                .find(|(declared, _)| *declared == symbol)
                .map(|(_, id)| *id)
                .ok_or_else(|| {
                    unavailable("scalar qualification has no retained domain declaration")
                })?;
            if self
                .catalog
                .domains
                .iter()
                .find(|domain| domain.id == id)
                .is_none_or(|domain| domain.carrier != carrier)
            {
                return Err(unavailable("scalar qualification has another carrier"));
            }
            domains.push(id);
        }
        if let Some(policy) = qualification.policy {
            let id = match self
                .policies
                .iter()
                .find(|(ty, declared, _)| *ty == carrier && *declared == policy)
            {
                Some((_, _, id)) => *id,
                None => {
                    let ScalarType::Integer(_) = carrier else {
                        return Err(unavailable("arithmetic policy on a noninteger carrier"));
                    };
                    let id = ScalarDomainId::new(self.catalog.domains.len() as u64 + 1)
                        .ok_or_else(|| unavailable("scalar policy identity overflow"))?;
                    let arithmetic = Policy::domain(Some(policy));
                    let identity =
                        terminal_semantics::scalar_qualifications::arithmetic_policy_identity(
                            arithmetic,
                        )
                        .ok_or_else(|| unavailable("arithmetic policy identity"))?;
                    let semantic_domain = self.next_semantic_domain(&unavailable)?;
                    self.catalog.domains.push(ScalarDomainDeclaration {
                        required_memberships: Some(Vec::new()),
                        predicate: None,
                        id,
                        semantic_domain,
                        identity: self.identities.intern(identity),
                        carrier,
                        establishment_routes: None,
                        access_policy: None,
                    });
                    self.policies.push((carrier, policy, id));
                    id
                }
            };
            domains.push(id);
        }
        domains.sort_unstable();
        if let Some(set) = self.catalog.sets.iter().find(|set| set.domains == domains) {
            return Ok(set.id);
        }
        let id = ScalarQualificationSetId::new(self.catalog.sets.len() as u64 + 1);
        self.catalog
            .sets
            .push(ScalarQualificationSet { id, domains });
        Ok(id)
    }
}
