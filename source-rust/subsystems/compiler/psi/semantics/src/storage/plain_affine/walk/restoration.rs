// Whole-referent restoration custody, qualification, content-projection, and
// access-policy replay for owned storage homes (`wiki/spec/terminal-psi/ownership.md`).
//
// When a machine moves a whole value out of an owned home through an exclusive
// reference (`MoveStructuralField` with `!structural_window_selects_child`) and
// restores that home with a replacement (`StoreStructuralField`), the walk
// replays the home's complete qualification contract:
//   - whole `qualifications`
//   - `projected_qualifications`
//   - `additional_input_qualifications`
//   - `qualification_establishments`
//   - conserved `content_projection` requirements
//   - domain `access_policy` operation rules (`readers`, `writers`, `observations`, `reach`)
// across both direct domains and transitive `required_domain_closure`.

use super::*;
use semantic_vocabulary::{StructuralDomainId, StructuralPlaceKind};
use terminal_psi::{
    StructuralDomainDeclaration, StructuralPathQualification, StructuralPathSegment,
    StructuralRecordStorage, TerminalMachine, TerminalModule,
};

/// Normalized qualification obligations collected for one structural place.
struct PlaceQualificationSet {
    whole: Box<[StructuralDomainId]>,
    projected: Box<[StructuralPathQualification]>,
    additional_whole: Box<[StructuralDomainId]>,
    additional_projected: Box<[StructuralPathQualification]>,
    established_whole: Box<[StructuralDomainId]>,
}

impl PlaceQualificationSet {
    fn all_whole(&self) -> impl Iterator<Item = StructuralDomainId> + '_ {
        self.whole
            .iter()
            .copied()
            .chain(self.additional_whole.iter().copied())
            .chain(self.established_whole.iter().copied())
    }

    fn all_projected(&self) -> impl Iterator<Item = &StructuralPathQualification> + '_ {
        self.projected
            .iter()
            .chain(self.additional_projected.iter())
    }

    fn beneath(&self, path: &[StructuralPathSegment]) -> Self {
        if path.is_empty() {
            return Self {
                whole: self.whole.clone(),
                projected: self.projected.clone(),
                additional_whole: self.additional_whole.clone(),
                additional_projected: self.additional_projected.clone(),
                established_whole: self.established_whole.clone(),
            };
        }
        let (whole, projected) =
            StructuralPathQualification::select(&self.whole, &self.projected, path);
        let (additional_whole, additional_projected) = StructuralPathQualification::select(
            &self.additional_whole,
            &self.additional_projected,
            path,
        );
        let (established_whole, _) =
            StructuralPathQualification::select(&self.established_whole, &[], path);
        Self {
            whole: sort_dedup_domains(whole),
            projected: sort_dedup_projected(projected),
            additional_whole: sort_dedup_domains(additional_whole),
            additional_projected: sort_dedup_projected(additional_projected),
            established_whole: sort_dedup_domains(established_whole),
        }
    }
}

fn sort_dedup_domains(mut domains: Vec<StructuralDomainId>) -> Box<[StructuralDomainId]> {
    if domains.len() > 1 {
        if !domains.is_sorted() {
            domains.sort_unstable();
        }
        domains.dedup();
    }
    domains.into_boxed_slice()
}

fn sort_dedup_projected(
    mut projected: Vec<StructuralPathQualification>,
) -> Box<[StructuralPathQualification]> {
    if projected.len() > 1 {
        if !projected.is_sorted() {
            projected.sort_unstable();
        }
        projected.dedup();
    }
    projected.into_boxed_slice()
}

fn collect_place_qualifications(
    machine: &TerminalMachine,
    body_view: BodyView<'_>,
    place: PlaceId,
) -> Result<PlaceQualificationSet, Error> {
    let slot = index(place.get())?;
    let place_row = machine
        .structural_places
        .get(slot)
        .filter(|row| row.id == place)
        .ok_or_else(|| Error::malformed("whole-referent place is outside the machine"))?;
    let mut whole = Vec::new();
    let mut projected = Vec::new();
    let mut additional_whole = Vec::new();
    let mut additional_projected = Vec::new();
    let mut established_whole = Vec::new();

    match place_row.kind {
        StructuralPlaceKind::Parameter { .. } => {
            let parameter = body_view
                .structural_parameter(machine, place)
                .ok_or_else(|| {
                    Error::malformed("whole-referent parameter place has no declaration")
                })?;
            whole.extend_from_slice(&parameter.qualifications);
            projected.extend_from_slice(&parameter.projected_qualifications);
            for qualification in &parameter.additional_input_qualifications {
                if qualification.path.is_empty() {
                    additional_whole.push(qualification.domain);
                } else {
                    additional_projected.push(qualification.clone());
                }
            }
        }
        StructuralPlaceKind::BlockParameter { block, position } => {
            let block_slot = body_view.block_at_identity(block).ok_or_else(|| {
                Error::malformed("whole-referent block parameter names an absent block")
            })?;
            let parameter = usize::try_from(position)
                .ok()
                .and_then(|ordinal| {
                    body_view
                        .block_structural_parameters(block_slot)
                        .get(ordinal)
                })
                .filter(|candidate| candidate.place == place)
                .ok_or_else(|| {
                    Error::malformed("whole-referent block parameter has no exact declaration")
                })?;
            whole.extend_from_slice(&parameter.qualifications);
            projected.extend_from_slice(&parameter.projected_qualifications);
            for qualification in &parameter.additional_input_qualifications {
                if qualification.path.is_empty() {
                    additional_whole.push(qualification.domain);
                } else {
                    additional_projected.push(qualification.clone());
                }
            }
        }
        StructuralPlaceKind::OperationResult { producer, .. } => {
            let operation = body_view.operation_by_id(producer).ok_or_else(|| {
                Error::malformed("whole-referent result place has no producing operation")
            })?;
            let result = operation.result.as_structural().ok_or_else(|| {
                Error::malformed("whole-referent result place has no structural result")
            })?;
            whole.extend_from_slice(&result.qualifications);
            projected.extend_from_slice(&result.projected_qualifications);
            for qualification in &result.additional_input_qualifications {
                if qualification.path.is_empty() {
                    additional_whole.push(qualification.domain);
                } else {
                    additional_projected.push(qualification.clone());
                }
            }
            for establishment in &result.qualification_establishments {
                established_whole.push(establishment.domain);
            }
        }
        StructuralPlaceKind::ByteSequenceLiteral { .. } => {
            for block_slot in 0..body_view.block_count() {
                for op_index in 0..body_view.block_op_count(block_slot) {
                    let operation = body_view.op_ref_at(block_slot, op_index)?;
                    if let terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                        destination,
                        qualifications,
                        ..
                    } = &operation.kind
                        && *destination == place
                    {
                        whole.extend_from_slice(qualifications);
                    }
                }
            }
        }
        StructuralPlaceKind::TrivialAffineLocal { .. } | StructuralPlaceKind::Result => {}
        StructuralPlaceKind::ProviderAttachment { .. } => {
            return Err(Error::unsupported("affine provider storage"));
        }
    }

    Ok(PlaceQualificationSet {
        whole: sort_dedup_domains(whole),
        projected: sort_dedup_projected(projected),
        additional_whole: sort_dedup_domains(additional_whole),
        additional_projected: sort_dedup_projected(additional_projected),
        established_whole: sort_dedup_domains(established_whole),
    })
}

fn domain_closure(
    module: &TerminalModule,
    domain_id: StructuralDomainId,
) -> Result<Vec<&StructuralDomainDeclaration>, Error> {
    let declaration = module
        .structural_domain(domain_id)
        .ok_or_else(|| Error::malformed("whole-referent restoration names an absent domain"))?;
    if declaration.has_no_required_memberships() {
        return Ok(vec![declaration]);
    }
    declaration
        .required_domain_closure(&module.types.structural_domains)
        .ok_or_else(|| {
            Error::malformed("whole-referent restoration domain has incomplete prerequisites")
        })
}

fn domain_implies(
    module: &TerminalModule,
    supplied_domain: StructuralDomainId,
    required_domain: StructuralDomainId,
) -> Result<bool, Error> {
    if supplied_domain == required_domain {
        return Ok(true);
    }
    let closure = domain_closure(module, supplied_domain)?;
    Ok(closure
        .into_iter()
        .any(|member| member.id == required_domain))
}

fn domain_has_content_projection(
    module: &TerminalModule,
    domain_id: StructuralDomainId,
) -> Result<bool, Error> {
    let closure = domain_closure(module, domain_id)?;
    Ok(closure
        .into_iter()
        .any(|member| member.content_projection.is_some()))
}

fn domain_is_plain_predicate_only(
    module: &TerminalModule,
    domain_id: StructuralDomainId,
) -> Result<bool, Error> {
    let closure = domain_closure(module, domain_id)?;
    Ok(closure.into_iter().all(|member| {
        member.content_projection.is_none()
            && member.establishment_routes.is_none()
            && !member
                .access_policy
                .as_ref()
                .is_some_and(|plan| plan.has_operation_rules())
    }))
}

fn whole_satisfies_domain(
    module: &TerminalModule,
    supplied: &PlaceQualificationSet,
    required_domain: StructuralDomainId,
) -> Result<bool, Error> {
    for candidate in supplied.all_whole() {
        if domain_implies(module, candidate, required_domain)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn projected_satisfies_domain(
    module: &TerminalModule,
    supplied: &PlaceQualificationSet,
    required_path: &[StructuralPathSegment],
    required_domain: StructuralDomainId,
) -> Result<bool, Error> {
    if required_path.is_empty() {
        return whole_satisfies_domain(module, supplied, required_domain);
    }
    for row in supplied.all_projected() {
        let path_covers = row.path.as_ref() == required_path
            || StructuralPathQualification::selected_suffix(&row.path, required_path) == Some(&[]);
        if path_covers && domain_implies(module, row.domain, required_domain)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn paths_overlap(left: &[StructuralPathSegment], right: &[StructuralPathSegment]) -> bool {
    StructuralPathQualification::selected_suffix(left, right).is_some()
        || StructuralPathQualification::selected_suffix(right, left).is_some()
}

fn machine_directly_matches_callers(
    module: &TerminalModule,
    machine_id: semantic_vocabulary::MachineId,
    allowed: &[(
        schema_reflection::CallableDescription,
        terminal_psi::StructuralEstablishmentRoute,
    )],
) -> bool {
    allowed.iter().any(|caller| {
        crate::structural_qualifications::caller_matches_machine(module, machine_id, caller)
            .unwrap_or(false)
    })
}

fn is_authorized_for_callers(
    module: &TerminalModule,
    machine: &TerminalMachine,
    home: PlaceId,
    allowed: &[(
        schema_reflection::CallableDescription,
        terminal_psi::StructuralEstablishmentRoute,
    )],
) -> bool {
    if allowed.is_empty() {
        return false;
    }
    if machine_directly_matches_callers(module, machine.id, allowed) {
        return true;
    }
    // Locals and operation results created inside this activation have no caller
    // lineage supplying their backing; only the executing machine itself can authorize them.
    let is_machine_parameter = machine
        .structural_parameters
        .iter()
        .any(|parameter| parameter.place == home);
    if !is_machine_parameter {
        return false;
    }
    // Walk incoming direct callers of `machine.id` in `module`. Every uncalled
    // root or module entry must pass through an authorized principal; fail closed
    // when no caller exists or any uncalled entry lacks authorization.
    if module.entry == Some(terminal_psi::TargetMachineCallable::Machine(machine.id)) {
        return false;
    }
    let mut visited = IdSet::default();
    let mut pending = vec![machine.id];
    let mut saw_any_caller = false;
    while let Some(callee_id) = pending.pop() {
        if !visited.insert(callee_id) {
            continue;
        }
        let mut callee_has_direct_caller = false;
        for candidate in &module.machines {
            let calls_callee = candidate.module_invocations().any(|call| {
                call.inputs.callee == callee_id && !call.inputs.structural_arguments.is_empty()
            });
            if !calls_callee {
                continue;
            }
            callee_has_direct_caller = true;
            saw_any_caller = true;
            if machine_directly_matches_callers(module, candidate.id, allowed) {
                continue;
            }
            if module.entry == Some(terminal_psi::TargetMachineCallable::Machine(candidate.id)) {
                return false;
            }
            pending.push(candidate.id);
        }
        if !callee_has_direct_caller {
            return false;
        }
    }
    saw_any_caller
}

fn check_access_policy_for_operation(
    module: &TerminalModule,
    machine: &TerminalMachine,
    home: PlaceId,
    declaration: &StructuralDomainDeclaration,
    relative: &[StructuralPathSegment],
    operation: access_vocabulary::AccessOperation,
) -> Result<(), Error> {
    let Some(plan) = &declaration.access_policy else {
        return Ok(());
    };
    if !plan.has_operation_rules() {
        return Ok(());
    }
    let is_access_view = module
        .structural_type(declaration.carrier)
        .is_some_and(|row| {
            matches!(
                row.shape,
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::AccessView(_),
                    ..
                }
            )
        });
    if plan.reach.services().len() != 0 && !is_access_view {
        return Err(Error::Violation {
            detail: "this memory access requires boundary reach not supplied by ordinary storage",
            site: None,
        });
    }
    for ((_, observation_path), demand) in &plan.observations {
        let Some(observation_path) = observation_path.as_deref() else {
            continue;
        };
        if !paths_overlap(observation_path, relative) {
            continue;
        }
        match demand {
            None => {
                return Err(Error::Violation {
                    detail: "this field is inaccessible",
                    site: None,
                });
            }
            Some((
                access_vocabulary::ObservationDemand::Stable {
                    read: _,
                    take: allow_take,
                    write: allow_write,
                    swap: _,
                },
                exposure,
            )) => {
                if *exposure == access_vocabulary::AccessExposure::BindingPrivate && !is_access_view
                {
                    return Err(Error::Violation {
                        detail: "binding-private field access requires its policy's access view",
                        site: None,
                    });
                }
                match operation {
                    access_vocabulary::AccessOperation::Take if !*allow_take => {
                        return Err(Error::Violation {
                            detail: "this field observation does not permit takes",
                            site: None,
                        });
                    }
                    access_vocabulary::AccessOperation::Write if !*allow_write => {
                        return Err(Error::Violation {
                            detail: "this field observation does not permit writes",
                            site: None,
                        });
                    }
                    access_vocabulary::AccessOperation::Read
                    | access_vocabulary::AccessOperation::Take
                    | access_vocabulary::AccessOperation::Write
                    | access_vocabulary::AccessOperation::Swap
                    | access_vocabulary::AccessOperation::CompoundMutation
                    | access_vocabulary::AccessOperation::Atomic(_) => {}
                }
            }
            Some((
                access_vocabulary::ObservationDemand::External {
                    read: external_read,
                    write: allow_write,
                },
                _,
            )) => {
                if !is_access_view {
                    return Err(Error::Violation {
                        detail: "external field observation requires an access view, not ordinary storage access",
                        site: None,
                    });
                }
                match operation {
                    access_vocabulary::AccessOperation::Take
                        if *external_read != access_vocabulary::ExternalRead::Take =>
                    {
                        return Err(Error::Violation {
                            detail: "this external field observation does not permit takes",
                            site: None,
                        });
                    }
                    access_vocabulary::AccessOperation::Write if !*allow_write => {
                        return Err(Error::Violation {
                            detail: "this external field observation does not permit writes",
                            site: None,
                        });
                    }
                    access_vocabulary::AccessOperation::Read
                    | access_vocabulary::AccessOperation::Take
                    | access_vocabulary::AccessOperation::Write
                    | access_vocabulary::AccessOperation::Swap
                    | access_vocabulary::AccessOperation::CompoundMutation
                    | access_vocabulary::AccessOperation::Atomic(_) => {}
                }
            }
            Some((access_vocabulary::ObservationDemand::Atomic(_), _)) => {
                return Err(Error::Violation {
                    detail: "ordinary non-atomic access cannot touch an atomic-observed field",
                    site: None,
                });
            }
        }
    }
    let (needs_read, needs_write) = operation.reads_and_writes();
    for (needed, rules, denial) in [
        (
            needs_read,
            &plan.readers,
            "this function is not allowed to read this value",
        ),
        (
            needs_write,
            &plan.writers,
            "this function is not allowed to write this value",
        ),
    ] {
        if !needed {
            continue;
        }
        for ((_, rule_path), allowed) in rules {
            let Some(rule_path) = rule_path.as_deref() else {
                return Err(Error::malformed(
                    "these access rules name a field without supported runtime storage",
                ));
            };
            if paths_overlap(rule_path, relative)
                && !is_authorized_for_callers(module, machine, home, allowed)
            {
                return Err(Error::Violation {
                    detail: denial,
                    site: None,
                });
            }
        }
    }
    Ok(())
}

fn check_home_access_policies(
    module: &TerminalModule,
    machine: &TerminalMachine,
    home: PlaceId,
    home_qualifications: &PlaceQualificationSet,
    backing_path: &[StructuralPathSegment],
    operation: access_vocabulary::AccessOperation,
) -> Result<(), Error> {
    let check_domain = |prefix: &[StructuralPathSegment],
                        domain_id: StructuralDomainId|
     -> Result<(), Error> {
        let relative: &[StructuralPathSegment] = if prefix.len() <= backing_path.len()
            && (StructuralPathQualification::selected_suffix(prefix, &backing_path[..prefix.len()])
                .is_some()
                || StructuralPathQualification::selected_suffix(
                    &backing_path[..prefix.len()],
                    prefix,
                )
                .is_some())
        {
            &backing_path[prefix.len()..]
        } else if backing_path.len() < prefix.len()
            && (StructuralPathQualification::selected_suffix(prefix, backing_path).is_some()
                || StructuralPathQualification::selected_suffix(
                    backing_path,
                    &prefix[..backing_path.len()],
                )
                .is_some())
        {
            &[]
        } else {
            return Ok(());
        };
        for member in domain_closure(module, domain_id)? {
            check_access_policy_for_operation(module, machine, home, member, relative, operation)?;
        }
        Ok(())
    };

    for domain_id in home_qualifications.all_whole() {
        check_domain(&[], domain_id)?;
    }
    for row in home_qualifications.all_projected() {
        check_domain(&row.path, row.domain)?;
    }
    Ok(())
}

fn machine_erases_domain_from_reference(
    module: &TerminalModule,
    machine: &TerminalMachine,
    body_view: BodyView<'_>,
    domain_id: StructuralDomainId,
) -> Result<bool, Error> {
    for change in &module.types.structural_qualification_changes {
        if change.machine != machine.id {
            continue;
        }
        let source = collect_place_qualifications(machine, body_view, change.source)?;
        let destination = collect_place_qualifications(machine, body_view, change.destination)?;
        let source_has_referent = source.projected.iter().any(|row| {
            row.path.as_ref() == [StructuralPathSegment::Referent] && row.domain == domain_id
        });
        let destination_has_referent = destination.projected.iter().any(|row| {
            row.path.as_ref() == [StructuralPathSegment::Referent] && row.domain == domain_id
        });
        if source_has_referent && !destination_has_referent {
            return Ok(true);
        }
    }
    Ok(false)
}

impl<'a> Analysis<'a> {
    /// Replays access-policy and conserved content-projection checks when a
    /// whole-referent `MoveStructuralField` vacates an owned home.
    pub(super) fn verify_whole_referent_extraction(
        &self,
        home: PlaceId,
        backing_path: &[StructuralPathSegment],
        extracted: Option<&terminal_psi::StructuralOperationResult>,
    ) -> Result<(), Error> {
        let root = self
            .root(home)?
            .ok_or_else(|| Error::malformed("whole-referent extraction has no tracked home"))?;
        if root.whole_restoration.is_byte_literal() {
            return Err(Error::Violation {
                detail: "immutable byte literal storage cannot be vacated by whole-referent extraction",
                site: None,
            });
        }
        if !root.whole_restoration.needs_qualification_replay() {
            return Ok(());
        }
        if root.whole_restoration.has_incomplete_domain_closure() {
            return Err(Error::malformed(
                "whole-referent restoration requires complete domain declarations",
            ));
        }
        let module = self.module.ok_or_else(|| {
            Error::malformed("whole-referent qualification replay requires its exact module")
        })?;
        let machine = self.body.ok_or_else(|| {
            Error::malformed("whole-referent qualification replay has no machine body")
        })?;
        let home_qualifications = collect_place_qualifications(machine, self.body_view, home)?;
        check_home_access_policies(
            module,
            machine,
            home,
            &home_qualifications,
            backing_path,
            access_vocabulary::AccessOperation::Take,
        )?;
        if root.whole_restoration.has_content_projection() {
            let extracted = extracted.ok_or_else(|| {
                Error::malformed("whole-referent extraction has no structural result")
            })?;
            let required = home_qualifications.beneath(backing_path);
            let extracted_qualifications =
                collect_place_qualifications(machine, self.body_view, extracted.place)?;
            for domain_id in required.all_whole() {
                if domain_has_content_projection(module, domain_id)?
                    && !whole_satisfies_domain(module, &extracted_qualifications, domain_id)?
                {
                    return Err(Error::Violation {
                        detail: "whole-referent extraction cannot drop a conserved content projection",
                        site: None,
                    });
                }
            }
            for row in required.all_projected() {
                if domain_has_content_projection(module, row.domain)?
                    && !projected_satisfies_domain(
                        module,
                        &extracted_qualifications,
                        &row.path,
                        row.domain,
                    )?
                {
                    return Err(Error::Violation {
                        detail: "whole-referent extraction cannot drop a conserved content projection",
                        site: None,
                    });
                }
            }
        }
        Ok(())
    }

    /// Replays qualification, content-projection, and access-policy checks when
    /// a `StoreStructuralField` restores a whole-referent window on an owned home.
    pub(super) fn verify_whole_referent_restoration(
        &self,
        home: PlaceId,
        backing_path: &[StructuralPathSegment],
        value: &StructuralArgument,
        is_partial_initializer: bool,
    ) -> Result<(), Error> {
        let root = self
            .root(home)?
            .ok_or_else(|| Error::malformed("whole-referent restoration has no tracked home"))?;
        if root.whole_restoration.is_byte_literal() {
            return Err(Error::Violation {
                detail: "immutable byte literal storage cannot be replaced by whole-referent restoration",
                site: None,
            });
        }
        if is_partial_initializer
            && (root.whole_restoration.needs_qualification_replay()
                || root.multiplicity == terminal_psi::StructuralMultiplicity::Linear)
        {
            return Err(Error::Violation {
                detail: "whole-referent restoration cannot install an incomplete value",
                site: None,
            });
        }
        if (root.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
            || root.whole_restoration.has_content_projection())
            && value.access != StructuralAccess::Owned
        {
            return Err(Error::Violation {
                detail: "whole-referent restoration requires owned replacement custody",
                site: None,
            });
        }
        if !root.whole_restoration.needs_qualification_replay() {
            return Ok(());
        }
        if root.whole_restoration.has_incomplete_domain_closure() {
            return Err(Error::malformed(
                "whole-referent restoration requires complete domain declarations",
            ));
        }
        let module = self.module.ok_or_else(|| {
            Error::malformed("whole-referent qualification replay requires its exact module")
        })?;
        let machine = self.body.ok_or_else(|| {
            Error::malformed("whole-referent qualification replay has no machine body")
        })?;
        let home_qualifications = collect_place_qualifications(machine, self.body_view, home)?;
        check_home_access_policies(
            module,
            machine,
            home,
            &home_qualifications,
            backing_path,
            access_vocabulary::AccessOperation::Write,
        )?;
        let required = home_qualifications.beneath(backing_path);
        let value_qualifications =
            collect_place_qualifications(machine, self.body_view, value.place)?
                .beneath(&value.path);

        for &domain_id in &required.whole {
            if whole_satisfies_domain(module, &value_qualifications, domain_id)? {
                continue;
            }
            if backing_path.is_empty()
                && domain_is_plain_predicate_only(module, domain_id)?
                && machine_erases_domain_from_reference(module, machine, self.body_view, domain_id)?
            {
                continue;
            }
            let detail = if domain_has_content_projection(module, domain_id)? {
                "whole-referent restoration does not re-establish the owned home's conserved content projection"
            } else {
                "whole-referent restoration does not re-establish the owned home's required domain qualification"
            };
            return Err(Error::Violation { detail, site: None });
        }
        for &domain_id in &required.established_whole {
            if whole_satisfies_domain(module, &value_qualifications, domain_id)? {
                continue;
            }
            let detail = if domain_has_content_projection(module, domain_id)? {
                "whole-referent restoration does not re-establish the owned home's conserved content projection"
            } else {
                "whole-referent restoration does not re-establish the owned home's qualification establishment"
            };
            return Err(Error::Violation { detail, site: None });
        }
        for &domain_id in &required.additional_whole {
            if whole_satisfies_domain(module, &value_qualifications, domain_id)? {
                continue;
            }
            let detail = if domain_has_content_projection(module, domain_id)? {
                "whole-referent restoration does not re-establish the owned home's conserved content projection"
            } else {
                "whole-referent restoration does not re-establish the owned home's additional input qualification"
            };
            return Err(Error::Violation { detail, site: None });
        }
        for row in &required.projected {
            if projected_satisfies_domain(module, &value_qualifications, &row.path, row.domain)? {
                continue;
            }
            let detail = if domain_has_content_projection(module, row.domain)? {
                "whole-referent restoration does not re-establish the owned home's conserved content projection"
            } else {
                "whole-referent restoration does not re-establish the owned home's projected qualification"
            };
            return Err(Error::Violation { detail, site: None });
        }
        for row in &required.additional_projected {
            if projected_satisfies_domain(module, &value_qualifications, &row.path, row.domain)? {
                continue;
            }
            let detail = if domain_has_content_projection(module, row.domain)? {
                "whole-referent restoration does not re-establish the owned home's conserved content projection"
            } else {
                "whole-referent restoration does not re-establish the owned home's additional input qualification"
            };
            return Err(Error::Violation { detail, site: None });
        }
        Ok(())
    }
}
