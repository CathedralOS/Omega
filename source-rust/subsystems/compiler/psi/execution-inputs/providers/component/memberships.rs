// Matches structural domain theories, required-membership closures, access policies, and establishment routes across separately numbered receiver and provider artifacts.

use semantic_vocabulary::{StructuralDomainId, StructuralTypeId};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, NominalDeclarationIdentity,
    StructuralDomainDeclaration, StructuralEstablishmentRoute, TerminalModule,
};

pub(super) type Memberships = Vec<(StructuralDomainId, StructuralDomainId)>;
pub(super) type InputMemberships = Vec<Memberships>;

pub(super) fn admit_input_memberships(
    receiver: &TerminalModule,
    required: &BoundaryMachineDeclaration,
    provider: &TerminalModule,
    supplied: &BoundaryMachineDeclaration,
) -> Result<InputMemberships, String> {
    if required.structural_parameters.len() != supplied.structural_parameters.len() {
        return Err("component input membership arities differ".into());
    }
    required
        .structural_parameters
        .iter()
        .zip(&supplied.structural_parameters)
        .map(|(left, right)| {
            if left.position != right.position
                || left.access != right.access
                || left.multiplicity != right.multiplicity
            {
                return Err("component input structural contracts differ".into());
            }
            admit_projections(
                receiver,
                &left.projected_qualifications,
                provider,
                &right.projected_qualifications,
            )?;
            admit_projections(
                receiver,
                &left.additional_input_qualifications,
                provider,
                &right.additional_input_qualifications,
            )?;
            admit_memberships(
                receiver,
                left.structural_type,
                &left.qualifications,
                provider,
                right.structural_type,
                &right.qualifications,
            )
            .map_err(|reason| format!("component input {reason}"))
        })
        .collect()
}

pub(super) fn admit_result_memberships(
    receiver: &TerminalModule,
    required: &BoundaryMachineDeclaration,
    provider: &TerminalModule,
    supplied: &BoundaryMachineDeclaration,
) -> Result<Memberships, String> {
    match (&supplied.result, &required.result) {
        (BoundaryMachineResult::Unit, BoundaryMachineResult::Unit) => Ok(Vec::new()),
        (BoundaryMachineResult::Scalar(left), BoundaryMachineResult::Scalar(right))
            if left == right =>
        {
            Ok(Vec::new())
        }
        (BoundaryMachineResult::Structural(left), BoundaryMachineResult::Structural(right)) => {
            if left.multiplicity != right.multiplicity {
                return Err("component result multiplicities differ".into());
            }
            admit_projections(
                provider,
                &left.projected_qualifications,
                receiver,
                &right.projected_qualifications,
            )?;
            admit_memberships(
                provider,
                left.structural_type,
                &left.qualifications,
                receiver,
                right.structural_type,
                &right.qualifications,
            )
            .map_err(|reason| format!("component result {reason}"))
        }
        _ => Err("component result kinds or scalar contracts differ".into()),
    }
}

fn unique_structural_domain(
    module: &TerminalModule,
    id: StructuralDomainId,
) -> Option<&StructuralDomainDeclaration> {
    let mut matches = module
        .types
        .structural_domains
        .iter()
        .filter(|row| row.id == id);
    let row = matches.next()?;
    matches.next().is_none().then_some(row)
}

fn admit_projections(
    source: &TerminalModule,
    supplied: &[terminal_psi::StructuralPathQualification],
    target: &TerminalModule,
    required: &[terminal_psi::StructuralPathQualification],
) -> Result<(), String> {
    use terminal_psi::StructuralPathSegment as Segment;
    let mut remaining = required.iter().collect::<Vec<_>>();
    for projection in supplied {
        let domain = unique_structural_domain(source, projection.domain)
            .ok_or("missing or ambiguous projected result domain")?;
        let mut matches =
            remaining.iter().enumerate().filter(|(_, candidate)| {
                let Some(other) = unique_structural_domain(target, candidate.domain) else {
                    return false;
                };
                projection.path.len() == candidate.path.len()
                    && projection.path.iter().zip(candidate.path.iter()).all(
                        |(left, right)| match (left, right) {
                            (Segment::Field(left), Segment::Field(right)) => {
                                NominalDeclarationIdentity::new(*left).same_identity_as(
                                    &source.identities,
                                    &NominalDeclarationIdentity::new(*right),
                                    &target.identities,
                                )
                            }
                            (Segment::Referent, Segment::Referent) => true,
                            _ => false,
                        },
                    )
                    && admit_memberships(
                        source,
                        domain.carrier,
                        &[domain.id],
                        target,
                        other.carrier,
                        &[other.id],
                    )
                    .is_ok()
            });
        let (Some((position, _)), None) = (matches.next(), matches.next()) else {
            return Err(format!(
                "component projected result memberships differ: {supplied:?} vs {required:?}"
            ));
        };
        remaining.swap_remove(position);
    }
    if !remaining.is_empty() {
        return Err("component result lacks required projected memberships".into());
    }
    Ok(())
}

fn carrier_identity(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Option<NominalDeclarationIdentity> {
    terminal_psi::unique_structural_declaration(&module.types.structural_types, id, &[])
        .map(|row| NominalDeclarationIdentity::new(row.identity))
}

fn admit_memberships(
    source_module: &TerminalModule,
    source_type: StructuralTypeId,
    source_required: &[StructuralDomainId],
    target_module: &TerminalModule,
    target_type: StructuralTypeId,
    target_required: &[StructuralDomainId],
) -> Result<Memberships, String> {
    let mut bindings = Vec::new();
    let carriers_match = carrier_identity(source_module, source_type)
        .zip(carrier_identity(target_module, target_type))
        .is_some_and(|(source_identity, target_identity)| {
            source_identity.same_identity_as(
                &source_module.identities,
                &target_identity,
                &target_module.identities,
            )
        });
    if carriers_match {
        // Pre-filter target domains for `target_type` once and cache each
        // target's `required_domain_closure` validity (0 = unchecked,
        // 1 = valid, 2 = invalid) so repeated `(source, target)` checks never
        // recompute the same target closure.
        let mut target_candidates: Vec<(&StructuralDomainDeclaration, u8)> = Vec::new();
        let mut targets_collected = false;
        for source in source_module
            .types
            .structural_domains
            .iter()
            .filter(|row| row.carrier == source_type)
        {
            if !source.complete_predicate_theory
                || source
                    .required_domain_closure(&source_module.types.structural_domains)
                    .is_none()
            {
                continue;
            }
            if !targets_collected {
                target_candidates.extend(
                    target_module
                        .types
                        .structural_domains
                        .iter()
                        .filter(|row| row.carrier == target_type && row.complete_predicate_theory)
                        .map(|row| (row, 0u8)),
                );
                targets_collected = true;
            }
            let mut destination = None;
            for (target, closure_state) in &mut target_candidates {
                if same_domain(source_module, source, target_module, target, closure_state) {
                    if destination.is_some() {
                        return Err("has ambiguous membership theories".into());
                    }
                    destination = Some(target.id);
                }
            }
            if let Some(destination) = destination {
                if bindings.iter().any(|&(existing_source, existing_target)| {
                    existing_source == source.id || existing_target == destination
                }) {
                    return Err("has ambiguous membership theories".into());
                }
                bindings.push((source.id, destination));
            }
        }
    }
    if source_required.is_empty() && target_required.is_empty() {
        return Ok(bindings);
    }
    let bindings_sorted =
        bindings.len() > 8 && bindings.windows(2).all(|pair| pair[0].0 < pair[1].0);
    let mut mapped = source_required
        .iter()
        .map(|source| {
            let found = if bindings_sorted {
                let first = bindings[0];
                if *source <= first.0 {
                    (*source == first.0).then_some(first.1)
                } else {
                    let last_index = bindings.len() - 1;
                    let last = bindings[last_index];
                    if *source >= last.0 {
                        (*source == last.0).then_some(last.1)
                    } else if last_index <= 1 {
                        None
                    } else {
                        bindings[1..last_index]
                            .binary_search_by_key(source, |(domain, _)| *domain)
                            .ok()
                            .map(|index| bindings[1 + index].1)
                    }
                }
            } else {
                bindings
                    .iter()
                    .find(|(domain, _)| domain == source)
                    .map(|(_, domain)| *domain)
            };
            found.ok_or_else(|| "membership theories differ".to_owned())
        })
        .collect::<Result<Vec<_>, _>>()?;
    if mapped.len() > 1 && !mapped.is_sorted() {
        mapped.sort_unstable();
    }
    if mapped != target_required {
        return Err("membership requirements differ".into());
    }
    Ok(bindings)
}

fn same_domain(
    left: &TerminalModule,
    source: &StructuralDomainDeclaration,
    right: &TerminalModule,
    target: &StructuralDomainDeclaration,
    target_closure_state: &mut u8,
) -> bool {
    if !source.complete_predicate_theory
        || !target.complete_predicate_theory
        || source.establishment_routes.is_none() != target.establishment_routes.is_none()
        || !NominalDeclarationIdentity::new(source.identity).same_identity_as(
            &left.identities,
            &NominalDeclarationIdentity::new(target.identity),
            &right.identities,
        )
    {
        return false;
    }
    let target_closure_ok = match *target_closure_state {
        1 => true,
        2 => false,
        _ => {
            let valid = target
                .required_domain_closure(&right.types.structural_domains)
                .is_some();
            *target_closure_state = if valid { 1 } else { 2 };
            valid
        }
    };
    if !target_closure_ok {
        return false;
    }
    let (Some(root_source_required), Some(root_target_required)) =
        (&source.required_memberships, &target.required_memberships)
    else {
        return false;
    };
    if root_source_required.len() != root_target_required.len() {
        return false;
    }
    if root_source_required.is_empty() {
        return same_domain_definition(left, source, right, target);
    }
    let mut pending = vec![(source, target)];
    let mut paired = Vec::new();
    while let Some((source, target)) = pending.pop() {
        let mut already_paired = false;
        for &(paired_source, paired_target) in &paired {
            if paired_source == source.id || paired_target == target.id {
                if paired_source != source.id || paired_target != target.id {
                    return false;
                }
                already_paired = true;
            }
        }
        if already_paired {
            continue;
        }
        if !same_domain_definition(left, source, right, target) {
            return false;
        }
        paired.push((source.id, target.id));
        let (Some(source_required), Some(target_required)) =
            (&source.required_memberships, &target.required_memberships)
        else {
            return false;
        };
        if source_required.len() != target_required.len() {
            return false;
        }
        for required in source_required {
            let Some(source_parent) = required_domain(left, source, *required) else {
                return false;
            };
            let mut matches = target_required.iter().filter_map(|required| {
                required_domain(right, target, *required).filter(|parent| {
                    NominalDeclarationIdentity::new(source_parent.identity).same_identity_as(
                        &left.identities,
                        &NominalDeclarationIdentity::new(parent.identity),
                        &right.identities,
                    )
                })
            });
            let Some(target_parent) = matches.next() else {
                return false;
            };
            if matches.next().is_some() {
                return false;
            }
            pending.push((source_parent, target_parent));
        }
    }
    true
}

fn required_domain<'a>(
    module: &'a TerminalModule,
    child: &StructuralDomainDeclaration,
    domain: semantic_vocabulary::DomainSemanticId,
) -> Option<&'a StructuralDomainDeclaration> {
    let mut matches = module
        .types
        .structural_domains
        .iter()
        .filter(|row| row.semantic_domain == domain && row.carrier == child.carrier);
    let row = matches.next()?;
    matches.next().is_none().then_some(row)
}

fn same_domain_definition(
    left: &TerminalModule,
    source: &StructuralDomainDeclaration,
    right: &TerminalModule,
    target: &StructuralDomainDeclaration,
) -> bool {
    if source.establishment_routes.is_none() != target.establishment_routes.is_none()
        || !terminal_semantics::structural_qualifications::same_access_policy(
            left, source, right, target,
        )
    {
        return false;
    }
    let same_name = |left_identity, right_identity| {
        NominalDeclarationIdentity::new(left_identity).same_identity_as(
            &left.identities,
            &NominalDeclarationIdentity::new(right_identity),
            &right.identities,
        )
    };
    if !source.complete_predicate_theory
        || !target.complete_predicate_theory
        || !same_name(source.identity, target.identity)
        || source.byte_predicate != target.byte_predicate
        || source
            .content_projection
            .as_ref()
            .map(|row| (&row.algebra, &row.expression))
            != target
                .content_projection
                .as_ref()
                .map(|row| (&row.algebra, &row.expression))
    {
        return false;
    }
    match (&source.predicate, &target.predicate) {
        (Some(source_predicate), Some(target_predicate))
            if source_predicate.proposition == target_predicate.proposition
                && terminal_semantics::domain_predicate_observes_no_storage(
                    left.types.structural_types.iter(),
                    source.carrier,
                    source_predicate,
                )
                && terminal_semantics::domain_predicate_observes_no_storage(
                    right.types.structural_types.iter(),
                    target.carrier,
                    target_predicate,
                ) => {}
        _ => return false,
    }
    let (Some(source_routes), Some(target_routes)) = (
        source.establishment_routes.as_deref(),
        target.establishment_routes.as_deref(),
    ) else {
        return true;
    };
    if source_routes.len() != target_routes.len() {
        return false;
    }
    if source_routes.is_empty() {
        return true;
    }
    fn sorted_routes<'a>(
        module: &'a TerminalModule,
        entries: &[StructuralEstablishmentRoute],
    ) -> Option<Vec<(u8, &'a str, &'a str)>> {
        let mut rows = entries
            .iter()
            .map(|route| {
                let kind = match route {
                    StructuralEstablishmentRoute::CheckedRequirement { .. } => 0u8,
                    StructuralEstablishmentRoute::ExactMachine { .. } => 1u8,
                    StructuralEstablishmentRoute::BoundaryRequirement { .. } => 2u8,
                };
                let declaration = route.declaration();
                let identity = route.identity();
                if module.identities.is_invocation_local(identity)
                    || module
                        .identities
                        .is_invocation_local(declaration.identity())
                {
                    return None;
                }
                let owner = module
                    .identities
                    .text(declaration.identity())
                    .filter(|name| !name.is_empty())?;
                module
                    .identities
                    .text(identity)
                    .filter(|name| !name.is_empty())
                    .map(|name| (kind, owner, name))
            })
            .collect::<Option<Vec<_>>>()?;
        if rows.len() > 1 && !rows.is_sorted() {
            rows.sort_unstable();
        }
        Some(rows)
    }
    sorted_routes(left, source_routes)
        .zip(sorted_routes(right, target_routes))
        .is_some_and(|(left_routes, right_routes)| left_routes == right_routes)
}
#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{DomainSemanticId, MachineId, PlaceId, Proposition};
    use terminal_psi::{
        StructuralDomainPredicate, StructuralRecordStorage, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    fn module(
        domain: u64,
        carrier: u64,
        pad_identity: bool,
        deny_issuance: bool,
    ) -> TerminalModule {
        let mut identities = TerminalIdentityTableBuilder::default();
        if pad_identity {
            identities.intern("unrelated declaration");
        }
        let carrier_identity = identities.intern("test::Cell");
        let domain_identity = identities.intern("test::Cell::Controlled");
        let carrier = StructuralTypeId::new(carrier).unwrap();
        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        module.identities = identities.build();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: carrier,
                identity: carrier_identity,
                quotient_carrier: None,
                owns_linear_claim: false,
                no_code_affine_cleanup: true,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: Vec::new(),
                },
            });
        module
            .types
            .structural_domains
            .push(StructuralDomainDeclaration {
                subject_identity: Default::default(),
                access_policy: None,
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: Some(StructuralDomainPredicate {
                    subject: PlaceId::new(1).unwrap(),
                    proposition: Proposition::Truth,
                }),
                id: StructuralDomainId::new(domain).unwrap(),
                semantic_domain: DomainSemanticId::new(domain).unwrap(),
                identity: domain_identity,
                carrier,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: deny_issuance.then(Vec::new),
            });
        module
    }

    fn policy_module(carrier: u64, pad: bool, with_cases: bool) -> TerminalModule {
        use schema_reflection::CaseDescription;
        use schema_reflection::DeclarationDescription;
        use schema_reflection::FieldDescription;
        use schema_reflection::SchemaNode;
        use schema_reflection::SchemaNodeHandle;
        use schema_reflection::SchemaQueryAuthority;
        use schema_reflection::SchemaShape;
        use schema_reflection::SemanticSchemaGraph;
        use semantic_vocabulary::{StructuralCaseId, StructuralFieldId};
        use terminal_psi::{
            BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
            StructuralFieldType, StructuralPathSegment,
        };
        let mut module = module(carrier, carrier, pad, false);
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        module.types.structural_types[0].declaration_identity = identities.intern("test::Cell");
        module.types.structural_domains[0].subject_identity = identities.intern("test::Cell");
        let root = SchemaNodeHandle::from_index(1);
        let left = SchemaNodeHandle::from_index(2);
        let right = SchemaNodeHandle::from_index(3);
        let value = SchemaNodeHandle::from_index(4);
        let mut nodes = vec![
            SchemaNode::Invalid,
            SchemaNode::Declaration(DeclarationDescription {
                owner_identity: "test::Cell".into(),
                identity_is_hermetic: true,
                name: "Cell".into(),
                shape: if with_cases {
                    SchemaShape::Sum
                } else {
                    SchemaShape::Empty
                },
                supply: "Ordinary".into(),
                multiplicity: "Unrestricted".into(),
                type_parameters: Vec::new(),
                lifetime_parameters: Vec::new(),
                parameter_references: Vec::new(),
                application_identity: Some("test::Cell".into()),
                members: if with_cases {
                    vec![left, right]
                } else {
                    Vec::new()
                },
                retired_identities: Vec::new(),
            }),
        ];
        let region = if with_cases {
            let case = StructuralCaseId::new(carrier + 1).unwrap();
            let key = identities.intern("value");
            module.types.structural_types[0].shape = StructuralTypeShape::Sum {
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: identities.intern("test::Cell::Left"),
                        id: case,
                        identity: identities.intern("Left"),
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: identities.intern("test::Cell::Left::value"),
                            inline_carrier: None,
                            id: StructuralFieldId::new(carrier + 3).unwrap(),
                            identity: key,
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Scalar(
                                semantic_vocabulary::ScalarType::BooleanBits(
                                    semantic_vocabulary::BooleanWidth::BYTE,
                                ),
                            ),
                            storage: None,
                        }],
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: identities.intern("test::Cell::Right"),
                        id: StructuralCaseId::new(carrier + 2).unwrap(),
                        identity: identities.intern("Right"),
                        fields: Vec::new(),
                    },
                ],
            };
            nodes.extend([
                SchemaNode::Case(CaseDescription {
                    member_identity: "test::Cell::Left".into(),
                    name: "Left".into(),
                    declaration_position: 0,
                    stable_number: None,
                    payload_fields: vec![value],
                    retired_payload_identities: Vec::new(),
                }),
                SchemaNode::Case(CaseDescription {
                    member_identity: "test::Cell::Right".into(),
                    name: "Right".into(),
                    declaration_position: 1,
                    stable_number: None,
                    payload_fields: Vec::new(),
                    retired_payload_identities: Vec::new(),
                }),
                SchemaNode::Field(FieldDescription {
                    member_identity: "test::Cell::Left::value".into(),
                    name: "value".into(),
                    declaration_position: 0,
                    stable_number: None,
                    erased: false,
                    qualified_type: "bool".into(),
                    nominal_references: Vec::new(),
                    owner_case: left,
                }),
            ]);
            (
                value,
                Some(vec![
                    StructuralPathSegment::Case(case),
                    StructuralPathSegment::Field(key),
                ]),
            )
        } else {
            (root, Some(Vec::new()))
        };
        let schema = SemanticSchemaGraph::from_nodes(
            nodes,
            root,
            SchemaQueryAuthority::OwningScope {
                requester_identity: "test::Cell::Controlled".into(),
            },
            Vec::new(),
        )
        .unwrap();
        module.types.structural_domains[0].access_policy =
            Some(terminal_psi::StructuralDomainAccessPlan {
                schema,
                issuance: None,
                readers: vec![(region, Vec::new())],
                writers: Vec::new(),
                consumers: Vec::new(),
                auto_cleanup: None,
                observations: Vec::new(),
                reach: Default::default(),
            });
        module.identities = identities.build();
        module
    }

    // Equal definitions use different local numbers. Changing an empty
    // subject, a case owner or an explicit denial must still change the
    // admitted policy; a matching name cannot supply missing source data.
    #[test]
    fn component_policies_keep_their_actual_source_roots_and_case_fields() {
        use schema_reflection::SchemaNode;
        use schema_reflection::SchemaNodeHandle;
        use schema_reflection::SemanticSchemaGraph;
        for with_cases in [false, true] {
            let source = policy_module(1, false, with_cases);
            let target = policy_module(9, true, with_cases);
            let compatible = |target: &TerminalModule| {
                let source_domain = &source.types.structural_domains[0];
                let target_domain = &target.types.structural_domains[0];
                admit_memberships(
                    &source,
                    source_domain.carrier,
                    &[source_domain.id],
                    target,
                    target_domain.carrier,
                    &[target_domain.id],
                )
                .is_ok()
            };
            assert!(
                compatible(&target),
                "resolve each module's own case, field and identity numbers"
            );
            let change_schema = |target: &mut TerminalModule, edit: fn(&mut Vec<SchemaNode>)| {
                let plan = target.types.structural_domains[0]
                    .access_policy
                    .as_mut()
                    .unwrap();
                let mut nodes = plan.schema.nodes().to_vec();
                edit(&mut nodes);
                plan.schema = SemanticSchemaGraph::from_nodes(
                    nodes,
                    plan.schema.root(),
                    plan.schema.authority().clone(),
                    plan.schema.source_revision().to_vec(),
                )
                .unwrap();
            };
            let mut unrelated = target.clone();
            change_schema(&mut unrelated, |nodes| {
                let SchemaNode::Declaration(root) = &mut nodes[1] else {
                    unreachable!()
                };
                root.owner_identity = "test::Other".into();
            });
            assert!(
                !compatible(&unrelated),
                "even an empty field roster needs its actual nominal root"
            );
            let mut application = target.clone();
            change_schema(&mut application, |nodes| {
                let SchemaNode::Declaration(root) = &mut nodes[1] else {
                    unreachable!()
                };
                root.application_identity = Some("test::Cell<Other>".into());
            });
            assert!(
                !compatible(&application),
                "the nominal root cannot replace its selected application"
            );
            let mut widened = target.clone();
            widened.types.structural_domains[0]
                .access_policy
                .as_mut()
                .unwrap()
                .readers
                .clear();
            assert!(
                !compatible(&widened),
                "an absent reader row cannot replace an explicit empty denial"
            );
            if with_cases {
                let mut wrong_case = target.clone();
                change_schema(&mut wrong_case, |nodes| {
                    let SchemaNode::Case(left) = &mut nodes[2] else {
                        unreachable!()
                    };
                    left.payload_fields.clear();
                    let SchemaNode::Case(right) = &mut nodes[3] else {
                        unreachable!()
                    };
                    right.payload_fields.push(SchemaNodeHandle::from_index(4));
                    let SchemaNode::Field(field) = &mut nodes[4] else {
                        unreachable!()
                    };
                    field.owner_case = SchemaNodeHandle::from_index(3);
                });
                assert!(
                    !compatible(&wrong_case),
                    "an existing field cannot borrow another case's source owner"
                );
                let mut synthetic = target.clone();
                synthetic.types.structural_types[0]
                    .shape
                    .fields_mut()
                    .next()
                    .unwrap()
                    .declaration_identity = Default::default();
                assert!(
                    !compatible(&synthetic),
                    "a matching field key cannot replace its source declaration"
                );
            }
        }
    }

    #[test]
    fn projected_memberships_require_the_same_field_and_issuer_policy() {
        use terminal_psi::{StructuralPathQualification, StructuralPathSegment};
        let source = module(1, 1, false, true);
        let target = module(7, 9, true, true);
        let projection = |module: &TerminalModule| StructuralPathQualification {
            path: [
                StructuralPathSegment::Field(module.types.structural_types[0].identity),
                StructuralPathSegment::Referent,
            ]
            .into(),
            domain: module.types.structural_domains[0].id,
        };
        let supplied = [projection(&source)];
        let required = [projection(&target)];
        admit_projections(&source, &supplied, &target, &required).unwrap();
        let changed = module(7, 9, true, false);
        assert!(admit_projections(&source, &supplied, &changed, &required).is_err());
        let mut other = required.clone();
        std::sync::Arc::make_mut(&mut other[0].path)[0] =
            StructuralPathSegment::Field(target.types.structural_domains[0].identity);
        assert!(admit_projections(&source, &supplied, &target, &other).is_err());
        assert!(admit_projections(&source, &[], &target, &required).is_err());
    }

    // Provider membership compatibility compares the actual declarations,
    // including issuer choice, even when each module numbers them differently.
    #[test]
    fn component_memberships_distinguish_empty_denial_from_unrestricted_issuance() {
        for deny in [false, true] {
            let receiver = module(1, 1, false, deny);
            let provider = module(7, 9, true, deny);
            let source = &receiver.types.structural_domains[0];
            let target = &provider.types.structural_domains[0];
            assert_ne!(source.identity, target.identity);
            assert_eq!(
                admit_memberships(
                    &receiver,
                    source.carrier,
                    &[source.id],
                    &provider,
                    target.carrier,
                    &[target.id]
                )
                .unwrap(),
                [(source.id, target.id)],
            );

            let mismatched = module(7, 9, true, !deny);
            let target = &mismatched.types.structural_domains[0];
            let reason = admit_memberships(&receiver, source.carrier, &[source.id], &mismatched, target.carrier, &[target.id])
                .expect_err("an empty issuer denial cannot substitute for unrestricted issuance in either direction");
            assert!(reason.contains("membership theories differ"), "{reason}");
        }
    }

    #[test]
    fn component_input_and_result_contracts_reject_access_multiplicity_and_projection_drift() {
        use semantic_vocabulary::BoundaryMachineId;
        use terminal_psi::{
            BoundaryCompletion, BoundaryDeclarationRole, BoundaryRequirementKind,
            BoundaryStructuralResultDeclaration, StructuralAccess, StructuralMultiplicity,
            StructuralParameterDeclaration, StructuralPathQualification, StructuralPathSegment,
        };

        let receiver = module(1, 1, false, true);
        let provider = module(7, 9, true, true);
        let make_boundary =
            |m: &TerminalModule,
             position: u32,
             access: StructuralAccess,
             multiplicity: StructuralMultiplicity,
             projected: Vec<StructuralPathQualification>,
             additional: Vec<StructuralPathQualification>,
             result_multiplicity: StructuralMultiplicity| {
                let carrier = m.types.structural_types[0].id;
                let domain = m.types.structural_domains[0].id;
                BoundaryMachineDeclaration {
                    id: BoundaryMachineId::new(1).unwrap(),
                    identity: m.types.structural_types[0].identity,
                    owner: NominalDeclarationIdentity::new(m.types.structural_types[0].identity),
                    role: BoundaryDeclarationRole::Callable,
                    kind: BoundaryRequirementKind::Trait,
                    completion: BoundaryCompletion::NormalReturn,
                    unconditional_termination: true,
                    attachment: None,
                    parameter_order: vec![terminal_psi::BoundaryParameterKind::Structural],
                    scalar_parameters: Vec::new(),
                    scalar_secret_parameters: Vec::new(),
                    crash_routes: Vec::new(),
                    structural_parameters: vec![StructuralParameterDeclaration {
                        place: PlaceId::new(1).unwrap(),
                        position,
                        structural_type: carrier,
                        multiplicity,
                        access,
                        qualifications: vec![domain].into(),
                        projected_qualifications: projected.into(),
                        additional_input_qualifications: additional.into(),
                    }],
                    result: BoundaryMachineResult::Structural(
                        BoundaryStructuralResultDeclaration {
                            structural_type: carrier,
                            multiplicity: result_multiplicity,
                            qualifications: vec![domain],
                            projected_qualifications: Vec::new(),
                        },
                    ),
                    result_lifetimes: None,
                    requires: Vec::new(),
                    normal_qualifications: Vec::new(),
                    scalar_domain_requirements: Vec::new(),
                    membership_requires: Vec::new(),
                    membership_ensures: Vec::new(),
                    scalar_requires: Vec::new(),
                    scalar_ensures: Vec::new(),
                    reference_outputs: Vec::new(),
                    program_local_root_introductions: Vec::new(),
                    content_guarantees: Vec::new(),
                    fixed_service_reach: Vec::new(),
                    service_reach_is_installation_bound: false,
                    owning_service: None,
                    published_service_ceiling: Vec::new(),
                    published_synchronous_entries: Vec::new(),
                    declaration: None,
                    numeric_intrinsic: None,
                }
            };
        let projection = |m: &TerminalModule| {
            vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(
                    m.types.structural_types[0].identity,
                )]
                .into(),
                domain: m.types.structural_domains[0].id,
            }]
        };

        let required = make_boundary(
            &receiver,
            0,
            StructuralAccess::SharedBorrow,
            StructuralMultiplicity::Unrestricted,
            projection(&receiver),
            projection(&receiver),
            StructuralMultiplicity::Unrestricted,
        );
        let supplied = make_boundary(
            &provider,
            0,
            StructuralAccess::SharedBorrow,
            StructuralMultiplicity::Unrestricted,
            projection(&provider),
            projection(&provider),
            StructuralMultiplicity::Unrestricted,
        );
        assert!(admit_input_memberships(&receiver, &required, &provider, &supplied).is_ok());
        assert!(admit_result_memberships(&receiver, &required, &provider, &supplied).is_ok());

        let mut wrong_access = supplied.clone();
        wrong_access.structural_parameters[0].access = StructuralAccess::MutableBorrow;
        assert!(admit_input_memberships(&receiver, &required, &provider, &wrong_access).is_err());

        let mut wrong_multiplicity = supplied.clone();
        wrong_multiplicity.structural_parameters[0].multiplicity = StructuralMultiplicity::Linear;
        assert!(
            admit_input_memberships(&receiver, &required, &provider, &wrong_multiplicity).is_err()
        );

        let mut wrong_position = supplied.clone();
        wrong_position.structural_parameters[0].position = 1;
        assert!(admit_input_memberships(&receiver, &required, &provider, &wrong_position).is_err());

        let mut missing_projected = supplied.clone();
        missing_projected.structural_parameters[0]
            .projected_qualifications
            .clear();
        assert!(
            admit_input_memberships(&receiver, &required, &provider, &missing_projected).is_err()
        );

        let mut missing_additional = supplied.clone();
        missing_additional.structural_parameters[0]
            .additional_input_qualifications
            .clear();
        assert!(
            admit_input_memberships(&receiver, &required, &provider, &missing_additional).is_err()
        );

        let mut wrong_result_multiplicity = supplied.clone();
        let BoundaryMachineResult::Structural(result) = &mut wrong_result_multiplicity.result
        else {
            unreachable!()
        };
        result.multiplicity = StructuralMultiplicity::Linear;
        assert!(
            admit_result_memberships(&receiver, &required, &provider, &wrong_result_multiplicity)
                .is_err()
        );
    }

    #[test]
    fn admit_memberships_rejects_duplicate_carriers_domains_and_non_injective_bindings() {
        let receiver = module(1, 1, false, false);
        let provider = module(2, 2, true, false);
        let r_type = receiver.types.structural_types[0].id;
        let p_type = provider.types.structural_types[0].id;
        let r_domain = receiver.types.structural_domains[0].id;
        let p_domain = provider.types.structural_domains[0].id;

        assert_eq!(
            admit_memberships(
                &receiver,
                r_type,
                &[r_domain],
                &provider,
                p_type,
                &[p_domain]
            ),
            Ok(vec![(r_domain, p_domain)])
        );

        // Two distinct source domains matching the same target domain violate injectivity.
        let mut non_injective_receiver = receiver.clone();
        let mut second_source = non_injective_receiver.types.structural_domains[0].clone();
        second_source.id = StructuralDomainId::new(9).unwrap();
        second_source.semantic_domain = DomainSemanticId::new(9).unwrap();
        non_injective_receiver
            .types
            .structural_domains
            .push(second_source);
        assert_eq!(
            admit_memberships(
                &non_injective_receiver,
                r_type,
                &[r_domain],
                &provider,
                p_type,
                &[p_domain]
            ),
            Err("has ambiguous membership theories".into())
        );

        // Duplicate carrier declaration fails closed instead of taking the first match.
        let mut dup_carrier_receiver = receiver.clone();
        let dup_carrier = dup_carrier_receiver.types.structural_types[0].clone();
        dup_carrier_receiver
            .types
            .structural_types
            .push(dup_carrier);
        assert!(
            admit_memberships(
                &dup_carrier_receiver,
                r_type,
                &[r_domain],
                &provider,
                p_type,
                &[p_domain]
            )
            .is_err()
        );

        // Duplicate projected domain ID fails closed in admit_projections.
        let mut dup_domain_receiver = receiver;
        let dup_domain = dup_domain_receiver.types.structural_domains[0].clone();
        dup_domain_receiver
            .types
            .structural_domains
            .push(dup_domain);
        let projection = vec![terminal_psi::StructuralPathQualification {
            path: [terminal_psi::StructuralPathSegment::Referent].into(),
            domain: r_domain,
        }];
        let target_projection = vec![terminal_psi::StructuralPathQualification {
            path: [terminal_psi::StructuralPathSegment::Referent].into(),
            domain: p_domain,
        }];
        assert!(
            admit_projections(
                &dup_domain_receiver,
                &projection,
                &provider,
                &target_projection
            )
            .is_err()
        );
    }
}
