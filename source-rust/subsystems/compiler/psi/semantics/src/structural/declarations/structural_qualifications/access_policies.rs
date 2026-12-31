// Validates structural and scalar domain access policies against their source schemas, access-view
// placements, and caller routes, and compares policies across modules.

use super::*;

fn validate_normalized_access_plan(plan: &terminal_psi::StructuralDomainAccessPlan) -> Judged<()> {
    let error = |detail| StructuralQualificationError {
        violation: None,
        machine: None,
        detail,
    };
    let projected = plan.clone().try_bind(
        |(node, _)| Ok::<_, StructuralQualificationError>(node),
        |(description, _)| Ok(description),
    )?;
    let normalized = access_admission::normalize_access_plan(projected.clone()).map_err(|_| {
        error("domain access rules have invalid semantic coordinates or descriptions")
    })?;
    if normalized != projected {
        return Err(error("domain access rules are not in normalized order"));
    }
    Ok(())
}

/// Validate each rule against the source declarations retained by this module.
/// A lookalike record, case or field cannot satisfy a policy for another one.
pub fn validate_access_policy(
    module: &TerminalModule,
    domain: &StructuralDomainDeclaration,
) -> Judged<()> {
    let Some(plan) = &domain.access_policy else {
        return Ok(());
    };
    let error = |detail| StructuralQualificationError {
        violation: None,
        machine: None,
        detail,
    };
    validate_normalized_access_plan(plan)?;
    let carrier = module
        .structural_type(domain.carrier)
        .ok_or_else(|| error("domain access rules have no carrier declaration"))?;
    if let StructuralTypeShape::PrimitiveScalar(scalar_carrier) = carrier.shape {
        return validate_scalar_access_plan_normalized(module, scalar_carrier, plan);
    }
    // Placed `AccessView` carriers are synthesized from a `LayoutStorage`
    // record and an observation-backed policy; validate additional access
    // policies (such as sealed provenance domains) against the view's exact
    // source schema declaration.
    let (schema_carrier, access_view) = if matches!(
        carrier.shape,
        StructuralTypeShape::Record {
            storage: terminal_psi::StructuralRecordStorage::AccessView(_),
            ..
        }
    ) {
        let mut views = module
            .access
            .access_view_plans
            .iter()
            .filter(|view| view.carrier == domain.carrier);
        let view = views
            .next()
            .ok_or_else(|| error("access-view domain access rules have no view plan"))?;
        if views.next().is_some() {
            return Err(error(
                "access-view domain access rules have multiple view plans",
            ));
        }
        let schema = module
            .structural_type(view.schema)
            .ok_or_else(|| error("access-view domain access rules have no schema carrier"))?;
        (schema, Some(view))
    } else {
        (carrier, None)
    };
    let owner = module
        .identities
        .text(schema_carrier.declaration_identity)
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| error("domain access subject has no exact source declaration"))?;
    let subject = module
        .identities
        .text(domain.subject_identity)
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| error("domain access subject has no exact applied identity"))?;
    if plan.schema.declaration().owner_identity.as_ref() != owner
        || (plan.schema.declaration().parameter_references.is_empty()
            && plan.schema.declaration().application_identity.as_deref() != Some(subject))
    {
        return Err(error(
            "domain access schema describes another subject declaration or application",
        ));
    }
    // A boundary-opaque subject publishes no storage. Its module carrier has
    // the shape of whichever representation the Build selected, which no
    // access rule may name, so the policy governs the whole subject only.
    let opaque = plan.schema.declaration().supply.as_ref() == "BoundaryOpaque";
    let source_cases: &[_] = if opaque {
        &[]
    } else {
        schema_carrier.shape.cases()
    };
    let mut cases = source_cases
        .iter()
        .map(|case| {
            let identity = module
                .identities
                .text(case.declaration_identity)
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| error("domain access case has no exact source declaration"))?;
            Ok((identity, case))
        })
        .collect::<Judged<Vec<_>>>()?;
    if cases.len() > 1 {
        if !cases.is_sorted_by(|left, right| left.0 <= right.0) {
            cases.sort_unstable_by(|left, right| left.0.cmp(right.0));
        }
        if cases.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(error(
                "domain access carrier repeats a source case declaration",
            ));
        }
    }
    let mut described_cases = 0usize;
    for member in &plan.schema.declaration().members {
        if let schema_reflection::SchemaNode::Case(case) = plan.schema.node(*member) {
            described_cases += 1;
            if cases
                .binary_search_by(|(identity, _)| identity.cmp(&case.member_identity.as_ref()))
                .is_err()
            {
                return Err(error(
                    "domain access schema differs from its carrier's source cases",
                ));
            }
        }
    }
    if described_cases != cases.len() {
        return Err(error(
            "domain access schema differs from its carrier's source cases",
        ));
    }
    let mut fields = schema_carrier
        .shape
        .fields_with_case()
        .filter(|_| !opaque)
        .map(|(case, field)| {
            let name = module
                .identities
                .text(field.declaration_identity)
                .filter(|name| !name.is_empty())
                .ok_or_else(|| {
                    error("domain access schema has a field without a source declaration")
                })?;
            Ok((name, case, field))
        })
        .collect::<Judged<Vec<_>>>()?;
    if fields.len() > 1 {
        if !fields.is_sorted_by(|left, right| left.0 <= right.0) {
            fields.sort_unstable_by(|left, right| left.0.cmp(right.0));
        }
        if fields.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(error(
                "domain access carrier repeats a source field declaration",
            ));
        }
    }
    let governed = plan
        .schema
        .governed_fields()
        .map_err(|_| error("domain access schema lost its complete subject field roster"))?;
    if governed.len() != fields.len() {
        return Err(error(
            "domain access schema differs from its carrier's source fields",
        ));
    }
    // Every described field keeps its source owner, even when no rule names
    // it. A later policy cannot borrow an unvalidated case or erased field.
    for (_, description) in &governed {
        let index = fields
            .binary_search_by(|(name, _, _)| name.cmp(&description.member_identity.as_ref()))
            .map_err(|_| error("domain access schema differs from its carrier's source fields"))?;
        let (_, case, field) = fields[index];
        let described_case = match plan.schema.node(description.owner_case) {
            schema_reflection::SchemaNode::Case(case) if description.owner_case.is_valid() => {
                Some(case.member_identity.as_ref())
            }
            _ if !description.owner_case.is_valid() => None,
            _ => return Err(error("domain access field has no valid schema case owner")),
        };
        let actual_case = case
            .map(|case| {
                module
                    .identities
                    .text(case.declaration_identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| error("domain access field lost its source case owner"))
            })
            .transpose()?;
        if described_case != actual_case {
            return Err(error("domain access field belongs to another source case"));
        }
        if description.erased != field.relevance.is_erased() {
            return Err(error("domain access field changed its runtime relevance"));
        }
    }
    let region = |(node, path): &(
        schema_reflection::SchemaNodeHandle,
        Option<Vec<StructuralPathSegment>>,
    )|
     -> Judged<()> {
        if *node == plan.schema.root() {
            return if path.as_deref() == Some(&[]) {
                Ok(())
            } else {
                Err(error("whole-subject access rule has another storage path"))
            };
        }
        let index = governed
            .binary_search_by_key(node, |(node, _)| *node)
            .map_err(|_| error("domain access rule names a field outside its subject"))?;
        let description = governed[index].1;
        let index = fields
            .binary_search_by(|(name, _, _)| name.cmp(&description.member_identity.as_ref()))
            .map_err(|_| error("domain access rule lost its source field"))?;
        let (_, case, field) = fields[index];
        if description.erased {
            return if path.is_none() {
                Ok(())
            } else {
                Err(error("erased access field has a fabricated storage path"))
            };
        }
        let matches = match (case, path.as_deref()) {
            (None, Some([StructuralPathSegment::Field(identity)])) => *identity == field.identity,
            (
                Some(case),
                Some(
                    [
                        StructuralPathSegment::Case(selected),
                        StructuralPathSegment::Field(identity),
                    ],
                ),
            ) => *selected == case.id && *identity == field.identity,
            _ => false,
        };
        if matches {
            Ok(())
        } else {
            Err(error(
                "domain access field has another declaration's storage path",
            ))
        }
    };
    for (coordinate, _) in plan.readers.iter().chain(&plan.writers) {
        region(coordinate)?;
    }
    for (coordinate, _) in &plan.observations {
        region(coordinate)?;
    }
    if let Some(view) = access_view {
        validate_access_view_policy_supply(view, plan, &error)?;
    }
    validate_access_callers(module, plan)
}

fn validate_access_view_policy_supply(
    view: &terminal_psi::TerminalAccessViewPlan,
    plan: &terminal_psi::StructuralDomainAccessPlan,
    error: &impl Fn(&'static str) -> StructuralQualificationError,
) -> Judged<()> {
    if !view.placement.reach().contains_all(&plan.reach) {
        return Err(error(
            "domain access policy requires boundary reach not covered by its access view placement",
        ));
    }
    let entries = view.placement.access().plan().entries();
    for ((_, path), demand) in &plan.observations {
        let Some((demand, exposure)) = demand else {
            continue;
        };
        let Some([StructuralPathSegment::Field(schema_field)]) = path.as_deref() else {
            return Err(error(
                "access-view observation rule must name a direct schema field",
            ));
        };
        let field_plan = view
            .fields
            .iter()
            .find(|field| field.schema_field == *schema_field)
            .ok_or_else(|| {
                error("access-view domain observation names a field absent from its view plan")
            })?;
        let entry = entries
            .get(field_plan.access_slot as usize)
            .ok_or_else(|| {
                error("access-view field plan references an absent placement access slot")
            })?;
        if !view_access_satisfies_observation(entry.access(), *demand, *exposure) {
            return Err(error(
                "access-view placement does not supply the field observation demanded by this domain policy",
            ));
        }
    }
    Ok(())
}

fn exposure_compatible(
    supplied: access_vocabulary::AccessExposure,
    demanded: access_vocabulary::AccessExposure,
) -> bool {
    !matches!(
        (supplied, demanded),
        (
            access_vocabulary::AccessExposure::BindingPrivate,
            access_vocabulary::AccessExposure::Exported,
        )
    )
}

fn atomic_permissions_contain(
    supplied: access_vocabulary::AtomicPermissions,
    demanded: access_vocabulary::AtomicPermissions,
) -> bool {
    supplied
        .bits()
        .into_iter()
        .zip(demanded.bits())
        .all(|(have, need)| !need || have)
}

fn view_access_satisfies_observation(
    supplied: &access_vocabulary::FieldAccess,
    demanded: access_vocabulary::ObservationDemand,
    demanded_exposure: access_vocabulary::AccessExposure,
) -> bool {
    use access_vocabulary::{ExternalRead, FieldAccess, ObservationDemand, ObservationModel};
    match demanded {
        ObservationDemand::Stable {
            read,
            take,
            write,
            swap,
        } => match supplied {
            FieldAccess::Stable {
                operations,
                exposure,
                ..
            } => {
                exposure_compatible(*exposure, demanded_exposure)
                    && (!read || operations.read)
                    && (!take || operations.take)
                    && (!write || operations.write)
                    && (!swap || operations.swap)
            }
            FieldAccess::Region {
                observation: ObservationModel::Stable,
                permissions,
                exposure,
                ..
            } => {
                exposure_compatible(*exposure, demanded_exposure)
                    && (!read || permissions.read)
                    && (!take || permissions.take)
                    && (!write || permissions.write)
                    && (!swap || permissions.swap)
            }
            _ => false,
        },
        ObservationDemand::External { read, write } => match supplied {
            FieldAccess::External {
                read: supplied_read,
                write: supplied_write,
                exposure,
                ..
            } => {
                exposure_compatible(*exposure, demanded_exposure)
                    && (!write || *supplied_write)
                    && (read == ExternalRead::None
                        || (read == ExternalRead::Read && *supplied_read == ExternalRead::Read)
                        || (read == ExternalRead::Take && *supplied_read == ExternalRead::Take))
            }
            FieldAccess::Stable {
                operations,
                exposure,
                ..
            } => {
                exposure_compatible(*exposure, demanded_exposure)
                    && (!write || operations.write)
                    && (read == ExternalRead::None
                        || (read == ExternalRead::Read && operations.read)
                        || (read == ExternalRead::Take && operations.take))
            }
            FieldAccess::Region {
                observation: ObservationModel::Stable | ObservationModel::External,
                permissions,
                exposure,
                ..
            } => {
                exposure_compatible(*exposure, demanded_exposure)
                    && (!write || permissions.write)
                    && (read == ExternalRead::None
                        || (read == ExternalRead::Read && permissions.read)
                        || (read == ExternalRead::Take && permissions.take))
            }
            _ => false,
        },
        ObservationDemand::Atomic(demanded_ops) => match supplied {
            FieldAccess::Atomic {
                operations,
                exposure,
                ..
            } => {
                exposure_compatible(*exposure, demanded_exposure)
                    && atomic_permissions_contain(*operations, demanded_ops)
            }
            FieldAccess::Region {
                observation: ObservationModel::Atomic,
                permissions,
                exposure,
                ..
            } => {
                exposure_compatible(*exposure, demanded_exposure)
                    && atomic_permissions_contain(permissions.atomic, demanded_ops)
            }
            _ => false,
        },
    }
}

fn scalar_type_atom(carrier: ScalarType) -> Option<schema_reflection::BuiltinTypeAtom> {
    use schema_reflection::BuiltinTypeAtom;
    use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerWidth};
    match carrier {
        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => Some(BuiltinTypeAtom::Bool),
        ScalarType::Integer(integer) => {
            if integer.is_address() {
                return (integer.sign() == IntegerSign::Unsigned)
                    .then_some(BuiltinTypeAtom::Address);
            }
            let IntegerWidth::Bits(bits) = integer.width()? else {
                return None;
            };
            let sign = match integer.sign() {
                IntegerSign::Signed => numerics::integer_carrier::IntegerSign::Signed,
                IntegerSign::Unsigned => numerics::integer_carrier::IntegerSign::Unsigned,
            };
            Some(BuiltinTypeAtom::Integer(
                numerics::integer_carrier::FixedInteger::new(sign, bits.into())?,
            ))
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Some(BuiltinTypeAtom::F32),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Some(BuiltinTypeAtom::F64),
        ScalarType::Callable(_) => None,
    }
}

fn validate_access_callers(
    module: &TerminalModule,
    plan: &terminal_psi::StructuralDomainAccessPlan,
) -> Judged<()> {
    let error = |detail| StructuralQualificationError {
        violation: None,
        machine: None,
        detail,
    };
    for (description, route) in plan
        .issuance
        .iter()
        .flatten()
        .chain(
            plan.readers
                .iter()
                .chain(&plan.writers)
                .flat_map(|(_, callers)| callers),
        )
        .chain(plan.consumers.iter().flatten())
        .chain(plan.auto_cleanup.iter())
    {
        if let StructuralEstablishmentRoute::ExactMachine {
            declaration,
            machine_identity,
        } = route
        {
            read_machine_caller_declaration(module, description, declaration, *machine_identity)?;
        }
        if description.0 != !matches!(route, StructuralEstablishmentRoute::ExactMachine { .. })
            || !module
                .identities
                .text(route.identity())
                .is_some_and(|value| !str::is_empty(value))
            || !module
                .identities
                .text(route.declaration().identity())
                .is_some_and(|value| !str::is_empty(value))
        {
            return Err(error(
                "domain access caller lost its complete declared route",
            ));
        }
    }
    Ok(())
}

/// Validate a scalar domain's whole-subject access policy against its declared
/// scalar carrier and canonical caller routes.
pub fn validate_scalar_access_policy(
    module: &TerminalModule,
    domain: &terminal_psi::ScalarDomainDeclaration,
) -> Judged<()> {
    let Some(plan) = &domain.access_policy else {
        return Ok(());
    };
    validate_scalar_access_plan(module, domain.carrier, plan)
}

fn validate_scalar_access_plan(
    module: &TerminalModule,
    carrier: ScalarType,
    plan: &terminal_psi::StructuralDomainAccessPlan,
) -> Judged<()> {
    validate_normalized_access_plan(plan)?;
    validate_scalar_access_plan_normalized(module, carrier, plan)
}

fn validate_scalar_access_plan_normalized(
    module: &TerminalModule,
    carrier: ScalarType,
    plan: &terminal_psi::StructuralDomainAccessPlan,
) -> Judged<()> {
    let error = |detail| StructuralQualificationError {
        violation: None,
        machine: None,
        detail,
    };
    let expected = scalar_type_atom(carrier)
        .ok_or_else(|| error("scalar domain access rules have an unsupported carrier"))?;
    if plan.schema.declaration().shape != schema_reflection::SchemaShape::Primitive(expected) {
        return Err(error(
            "domain access schema describes another subject declaration or application",
        ));
    }
    let governed = plan
        .schema
        .governed_fields()
        .map_err(|_| error("domain access schema lost its complete subject field roster"))?;
    if !governed.is_empty() || !plan.schema.declaration().members.is_empty() {
        return Err(error(
            "scalar domain access schema cannot declare structural members",
        ));
    }
    let whole_only = |(node, path): &(
        schema_reflection::SchemaNodeHandle,
        Option<Vec<StructuralPathSegment>>,
    )|
     -> Judged<()> {
        if *node == plan.schema.root() && path.as_deref() == Some(&[]) {
            Ok(())
        } else {
            Err(error(
                "scalar domain access rule must target only the whole subject",
            ))
        }
    };
    for (coordinate, _) in plan
        .readers
        .iter()
        .chain(&plan.writers)
        .map(|(coordinate, _)| (coordinate, ()))
        .chain(
            plan.observations
                .iter()
                .map(|(coordinate, _)| (coordinate, ())),
        )
    {
        whole_only(coordinate)?;
    }
    validate_access_callers(module, plan)
}

/// Each module numbers its cases and fields independently. Compare the rules
/// through their resolved source declarations after validating each module's
/// links, so matching numbers alone cannot make different policies equal.
pub fn same_access_policy(
    left: &TerminalModule,
    source: &StructuralDomainDeclaration,
    right: &TerminalModule,
    target: &StructuralDomainDeclaration,
) -> bool {
    fn semantic_plan<'m>(
        module: &'m TerminalModule,
        domain: &StructuralDomainDeclaration,
    ) -> Option<
        access_admission::AccessPlan<
            schema_reflection::SchemaNodeHandle,
            (
                schema_reflection::CallableDescription,
                (u8, &'m str, &'m str),
            ),
        >,
    > {
        validate_access_policy(module, domain).ok()?;
        domain
            .access_policy
            .clone()?
            .try_bind(
                |(node, _)| Ok::<_, ()>(node),
                |(description, route)| {
                    let kind = match route {
                        StructuralEstablishmentRoute::ExactMachine { .. } => 0,
                        StructuralEstablishmentRoute::CheckedRequirement { .. } => 1,
                        StructuralEstablishmentRoute::BoundaryRequirement { .. } => 2,
                    };
                    let declaration = route.declaration().identity();
                    let callable = route.identity();
                    if module.identities.is_invocation_local(declaration)
                        || module.identities.is_invocation_local(callable)
                    {
                        return Err(());
                    }
                    let owner = module
                        .identities
                        .text(declaration)
                        .filter(|name| !name.is_empty())
                        .ok_or(())?;
                    let callable = module
                        .identities
                        .text(callable)
                        .filter(|name| !name.is_empty())
                        .ok_or(())?;
                    Ok((description, (kind, owner, callable)))
                },
            )
            .ok()
    }
    match (&source.access_policy, &target.access_policy) {
        (None, None) => true,
        (Some(_), Some(_)) => semantic_plan(left, source)
            .zip(semantic_plan(right, target))
            .is_some_and(|(left_plan, right_plan)| left_plan == right_plan),
        _ => false,
    }
}

pub(super) fn validate_access_policies(module: &TerminalModule) -> Judged<()> {
    for domain in &module.types.structural_domains {
        validate_access_policy(module, domain)?;
    }
    for domain in &module.types.scalar_qualifications.domains {
        validate_scalar_access_policy(module, domain)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use access_vocabulary::{
        AccessExposure, AtomicPermissions, ExternalRead, FieldAccess, ObservationDemand,
        StablePermissions,
    };

    #[test]
    fn stable_supply_checks_exact_permission_subset_and_exposure() {
        let supplied = FieldAccess::Stable {
            transfer_width_bits: 64,
            operations: StablePermissions {
                read: true,
                take: false,
                write: true,
                swap: false,
            },
            exposure: AccessExposure::Exported,
        };
        assert!(view_access_satisfies_observation(
            &supplied,
            ObservationDemand::Stable {
                read: true,
                take: false,
                write: false,
                swap: false,
            },
            AccessExposure::Exported,
        ));
        assert!(view_access_satisfies_observation(
            &supplied,
            ObservationDemand::Stable {
                read: true,
                take: false,
                write: true,
                swap: false,
            },
            AccessExposure::BindingPrivate,
        ));
        // Missing take or swap must be rejected.
        assert!(!view_access_satisfies_observation(
            &supplied,
            ObservationDemand::Stable {
                read: true,
                take: true,
                write: false,
                swap: false,
            },
            AccessExposure::Exported,
        ));
        assert!(!view_access_satisfies_observation(
            &supplied,
            ObservationDemand::Stable {
                read: false,
                take: false,
                write: false,
                swap: true,
            },
            AccessExposure::Exported,
        ));
        // BindingPrivate supply cannot widen to Exported demand.
        let private_supply = FieldAccess::Stable {
            transfer_width_bits: 64,
            operations: StablePermissions {
                read: true,
                take: true,
                write: true,
                swap: true,
            },
            exposure: AccessExposure::BindingPrivate,
        };
        assert!(!view_access_satisfies_observation(
            &private_supply,
            ObservationDemand::Stable {
                read: true,
                take: false,
                write: false,
                swap: false,
            },
            AccessExposure::Exported,
        ));
        assert!(view_access_satisfies_observation(
            &private_supply,
            ObservationDemand::Stable {
                read: true,
                take: false,
                write: false,
                swap: false,
            },
            AccessExposure::BindingPrivate,
        ));
    }

    #[test]
    fn external_and_stable_compatibility_follows_spec_direction() {
        let stable_supply = FieldAccess::Stable {
            transfer_width_bits: 32,
            operations: StablePermissions {
                read: true,
                take: false,
                write: false,
                swap: false,
            },
            exposure: AccessExposure::Exported,
        };
        // Stable supply satisfies conservative External read demand.
        assert!(view_access_satisfies_observation(
            &stable_supply,
            ObservationDemand::External {
                read: ExternalRead::Read,
                write: false,
            },
            AccessExposure::Exported,
        ));
        // Stable supply without write rejects External write demand.
        assert!(!view_access_satisfies_observation(
            &stable_supply,
            ObservationDemand::External {
                read: ExternalRead::Read,
                write: true,
            },
            AccessExposure::Exported,
        ));
        // External supply cannot satisfy Stable demand.
        let external_supply = FieldAccess::External {
            transfer_width_bits: 32,
            read: ExternalRead::Read,
            write: true,
            exposure: AccessExposure::Exported,
        };
        assert!(!view_access_satisfies_observation(
            &external_supply,
            ObservationDemand::Stable {
                read: true,
                take: false,
                write: false,
                swap: false,
            },
            AccessExposure::Exported,
        ));
        // External Read supply rejects External Take demand.
        assert!(!view_access_satisfies_observation(
            &external_supply,
            ObservationDemand::External {
                read: ExternalRead::Take,
                write: false,
            },
            AccessExposure::Exported,
        ));
        assert!(view_access_satisfies_observation(
            &external_supply,
            ObservationDemand::External {
                read: ExternalRead::Read,
                write: true,
            },
            AccessExposure::Exported,
        ));
    }

    #[test]
    fn atomic_demand_requires_matching_atomic_supply() {
        let supplied_operations = AtomicPermissions {
            load: true,
            fetch_add: true,
            ..Default::default()
        };
        let atomic_supply = FieldAccess::Atomic {
            transfer_width_bits: 64,
            operations: supplied_operations,
            exposure: AccessExposure::Exported,
        };
        let load_only = AtomicPermissions {
            load: true,
            ..Default::default()
        };
        assert!(view_access_satisfies_observation(
            &atomic_supply,
            ObservationDemand::Atomic(load_only),
            AccessExposure::Exported,
        ));
        let store_only = AtomicPermissions {
            store: true,
            ..Default::default()
        };
        assert!(!view_access_satisfies_observation(
            &atomic_supply,
            ObservationDemand::Atomic(store_only),
            AccessExposure::Exported,
        ));
        // Stable supply cannot satisfy Atomic demand.
        let stable_supply = FieldAccess::Stable {
            transfer_width_bits: 64,
            operations: StablePermissions {
                read: true,
                take: true,
                write: true,
                swap: true,
            },
            exposure: AccessExposure::Exported,
        };
        assert!(!view_access_satisfies_observation(
            &stable_supply,
            ObservationDemand::Atomic(load_only),
            AccessExposure::Exported,
        ));
    }
}
