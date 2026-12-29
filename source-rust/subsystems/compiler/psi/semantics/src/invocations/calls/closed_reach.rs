// Validates closed-reach specialization commitments, operational/write-frame callback dependencies, and static callback call occurrences.

use terminal_psi::{ClosedReachParameter, TerminalModule};

fn validate_telescope(
    kinds: &[u8],
    telescope: &[ClosedReachParameter],
) -> Result<(), &'static str> {
    if kinds.len() != telescope.len()
        || !kinds.iter().zip(telescope).all(|(kind, parameter)| {
            *kind
                == match parameter {
                    ClosedReachParameter::Type { .. } => 0,
                    ClosedReachParameter::Const { .. } => 1,
                    ClosedReachParameter::Proposition { .. } => 2,
                    ClosedReachParameter::Machine(_) => 3,
                }
        })
    {
        return Err("closed reach arguments differ from their complete declaration telescope");
    }
    if telescope.iter().any(|parameter| {
        matches!(
            parameter,
            ClosedReachParameter::Const { argument } if !argument.is_canonical_static_value()
        )
    }) {
        return Err("closed reach telescope has no canonical static carrier and value");
    }
    Ok(())
}

/// Copies of an application commitment do not bind its arguments. Recompute
/// it from the exact template and retained scalar/type arguments before
/// those arguments can identify a caller.
pub(crate) fn validate_machine_application_arguments(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> Result<(), &'static str> {
    let specialization = machine
        .declaration
        .as_ref()
        .and_then(|declaration| declaration.specialization.as_ref())
        .ok_or("machine application has no checked specialization")?;
    let application = machine
        .closed_reach_application
        .as_ref()
        .ok_or("machine application has no retained arguments")?;
    if specialization.capture.is_some() || application.capture.is_some() {
        return Err("machine application needs its complete capture argument commitment");
    }
    if specialization.template_semantic_declaration != application.template_identity
        || specialization.commitment != application.specialization_commitment
    {
        return Err("machine application differs from its checked declaration");
    }
    validate_telescope(&application.parameter_kinds, &application.telescope)?;
    let callable = module
        .identities
        .text(specialization.template_callable)
        .ok_or("machine application has no original callable identity")?;
    let mut commitment =
        application_identity::conformance_identity::MachineApplicationCommitment::new(callable)?;
    for parameter in &application.telescope {
        match parameter {
            ClosedReachParameter::Type { argument } => commitment.type_argument(argument)?,
            ClosedReachParameter::Const { argument } => commitment.const_argument(argument)?,
            ClosedReachParameter::Proposition { .. } | ClosedReachParameter::Machine(_) => {
                return Err(
                    "machine application needs its complete machine or proof argument commitment",
                );
            }
        }
    }
    if commitment.finish() != specialization.commitment {
        return Err("machine application arguments differ from their retained commitment");
    }
    Ok(())
}

fn validate_operational_contract<'identity>(
    base: [u8; 32],
    commitment: [u8; 32],
    application: &terminal_psi::ClosedReachApplication,
    suspension: &terminal_psi::ContractDependency<bool, Vec<u32>>,
    blocking: &terminal_psi::ContractDependency<bool, Vec<u32>>,
    crashes: &[terminal_psi::ContractDependency<bool, Vec<u32>>; 2],
    termination: &terminal_psi::ContractDependency<bool, Vec<u32>>,
    write_frame: &terminal_psi::ClosedWriteFrameDependency,
    service_identity: impl Fn(semantic_vocabulary::ServiceId) -> Option<&'identity str>,
    write_path: impl Fn(
        u32,
        &[semantic_vocabulary::StructuralFieldId],
    ) -> Result<terminal_psi::PortableWriteEntry, &'static str>,
) -> Result<([bool; 5], terminal_psi::PublishedWriteFrame), &'static str> {
    if base == [0; 32]
        || terminal_psi::closed_reach_template_commitment(
            base,
            application.parameters(),
            suspension,
            blocking,
            crashes,
            termination,
            write_frame,
            service_identity,
            write_path,
        )? != commitment
    {
        return Err("closed callback contract differs from its committed bounds or dependencies");
    }
    let evaluate = |term: &terminal_psi::ContractDependency<bool, Vec<u32>>,
                    axis: usize|
     -> Result<bool, &'static str> {
        term.evaluate(|parameter| {
            let Some(ClosedReachParameter::Machine(binding)) = application.parameter(parameter)
            else {
                return Err("closed callback dependency is outside its exact machine telescope");
            };
            Ok(match axis {
                0 => binding.selected_may_suspend,
                1 => binding.selected_may_block,
                2 => binding.selected_crashes[0],
                3 => binding.selected_crashes[1],
                _ => !binding.selected_terminates,
            })
        })
    };
    let writes = terminal_psi::evaluate_write_frame_dependency(write_frame, |parameter| {
        let Some(ClosedReachParameter::Machine(binding)) = application.parameter(parameter) else {
            return Err("closed write-frame dependency is outside its exact machine telescope");
        };
        Ok(binding.selected_writes.as_deref())
    })?;
    Ok((
        [
            evaluate(suspension, 0)?,
            evaluate(blocking, 1)?,
            evaluate(&crashes[0], 2)?,
            evaluate(&crashes[1], 3)?,
            evaluate(termination, 4)?,
        ],
        writes,
    ))
}

/// Derive a closed body's write term from exact callback sites and
/// compose the already derived terms of its forwarded calls.
pub fn body_write_dependency(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    forwarded_calls: &[terminal_psi::ClosedForwardedCall],
) -> Result<terminal_psi::ClosedWriteFrameDependency, &'static str> {
    let static_callbacks: Vec<_> = machine
        .module_invocations()
        .filter_map(|invocation| {
            Some((
                invocation.site,
                invocation.static_reach_binding?,
                invocation.inputs.callee,
            ))
        })
        .collect();
    let request = crate::borrowed_storage::DirectWriteFrameRequest {
        owner: machine.id,
        static_callbacks: &static_callbacks,
        forwarded_calls,
    };
    let mut derived = crate::borrowed_storage::direct_write_frame_dependencies(module, &[request])
        .map_err(|error| error.detail)?;
    let Some(mut direct) = derived.pop() else {
        return Err("closed write-frame body validation lost its machine");
    };
    for site in &direct.forwarded {
        let callee = module
            .machine(site.callee)
            .ok_or("closed forwarded call callee is absent")?;
        let callee_app = callee
            .closed_reach_application
            .as_ref()
            .ok_or("closed forwarded call callee has no retained application")?;
        let substituted = terminal_psi::substitute_write_frame_dependency(
            &callee_app.write_frame_dependency,
            |callee_formal| site.arg_targets.slot(callee_formal),
            |callee_binder| {
                if let Ok(binding_index) = site
                    .bindings
                    .binary_search_by_key(&callee_binder, |(binder, _)| *binder)
                {
                    Ok(Ok(site.bindings[binding_index].1))
                } else {
                    let Some(ClosedReachParameter::Machine(binding)) =
                        callee_app.parameter(callee_binder)
                    else {
                        return Err("forwarded write-frame dependency is outside callee telescope");
                    };
                    Ok(Err(binding.selected_writes.as_deref()))
                }
            },
            64,
        )?;
        terminal_psi::join_write_frame_dependency(&mut direct.term, &substituted);
    }
    Ok(direct.term)
}

fn validate_write_frame_body(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    application: &terminal_psi::ClosedReachApplication,
) -> Result<(), &'static str> {
    let Some(published) = &application.write_frame_dependency else {
        return Ok(());
    };
    let Some(required) = body_write_dependency(module, machine, &application.forwarded_calls)?
    else {
        return Err("closed callback dependency omits a write effect of its body");
    };
    let covers_path = |path: &(u32, Vec<semantic_vocabulary::StructuralFieldId>)| {
        published
            .concrete
            .iter()
            .any(|prior| prior.0 == path.0 && path.1.starts_with(&prior.1))
    };
    if required.concrete.iter().any(|path| !covers_path(path)) {
        return Err("closed callback dependency omits a write effect of its body");
    }
    for projection in &required.parameters {
        if published.parameters.binary_search(projection).is_err() {
            return Err("closed callback dependency omits a write effect of its body");
        }
    }
    Ok(())
}

// Direct and forwarded calls both establish the same structural occurrence.
// Keep the first 64 binders inline and reuse the overflow buffer across machines.
#[derive(Default)]
struct BinderOccurrences {
    first_word: u64,            // Bitset for binder positions `0..64`.
    additional_words: Vec<u64>, // Bitset words for positions `>= 64`, sized from the bounded dependency limit.
}

impl BinderOccurrences {
    fn reset(&mut self, parameter_count: usize) {
        self.first_word = 0;
        self.additional_words.clear();
        let word_count = parameter_count.saturating_sub(64).div_ceil(64);
        self.additional_words.resize(word_count, 0);
    }

    fn record(&mut self, binder: u32) {
        let bit = 1u64 << (binder % 64);
        match (binder / 64) as usize {
            0 => self.first_word |= bit,
            word => {
                // Direct call positions are checked later against their exact
                // invocation. Never grow scratch from an unchecked position.
                if let Some(bits) = self.additional_words.get_mut(word - 1) {
                    *bits |= bit;
                }
            }
        }
    }

    fn contains(&self, binder: u32) -> bool {
        let bits = match (binder / 64) as usize {
            0 => self.first_word,
            word => self
                .additional_words
                .get(word - 1)
                .copied()
                .unwrap_or_default(),
        };
        bits & (1u64 << (binder % 64)) != 0
    }
}

#[test]
fn binder_occurrences_share_words_and_reset_between_applications() {
    let mut occurrences = BinderOccurrences::default();
    occurrences.reset(64);
    for binder in [63, 0, 63, 0, u32::MAX] {
        occurrences.record(binder);
    }
    assert!(occurrences.contains(0) && occurrences.contains(63));
    assert!(!occurrences.contains(1) && !occurrences.contains(64));
    assert_eq!(occurrences.additional_words.capacity(), 0);

    occurrences.reset(129);
    assert!(!occurrences.contains(0) && !occurrences.contains(63));
    for binder in [128, 64, 127, 64] {
        occurrences.record(binder);
    }
    assert_eq!(occurrences.additional_words.len(), 2);
    assert!(occurrences.contains(64) && occurrences.contains(127) && occurrences.contains(128));
    assert!(!occurrences.contains(0) && !occurrences.contains(63));
    let storage = occurrences.additional_words.as_ptr();
    occurrences.reset(1);
    occurrences.reset(129);
    assert_eq!(occurrences.additional_words.as_ptr(), storage);
    assert!((0..129).all(|binder| !occurrences.contains(binder)));
}

// Published declarations are in identity order. Only unfinished modules
// need a separate index, and that index borrows the original rows.
struct DeclarationIndex<'module, Row, Key> {
    rows: &'module [Row], // Original slice; queried directly by 1-based slot or binary search when strictly ordered.
    sorted: std::sync::Arc<[&'module Row]>, // Non-empty only when `rows` is not strictly increasing by `identity`.
    identity: Key,
}

impl<'module, Row, Key, Identity> DeclarationIndex<'module, Row, Key>
where
    Key: Fn(&Row) -> Identity,
    Identity: arena::NumericId,
{
    fn new(rows: &'module [Row], identity: Key) -> Option<Self> {
        let mut sorted: std::sync::Arc<[&Row]> = std::sync::Arc::default();
        if !rows
            .windows(2)
            .all(|pair| identity(&pair[0]) < identity(&pair[1]))
        {
            let mut entries: Vec<&Row> = rows.iter().collect();
            entries.sort_unstable_by_key(|row| identity(row));
            if entries
                .windows(2)
                .any(|pair| identity(pair[0]) == identity(pair[1]))
            {
                return None;
            }
            sorted = std::sync::Arc::from(entries);
        }
        Some(Self {
            rows,
            sorted,
            identity,
        })
    }

    fn find(&self, target: Identity) -> Option<&'module Row> {
        if let Some(position) = target
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && let Some(row) = self.rows.get(position)
            && (self.identity)(row) == target
        {
            return Some(row);
        }
        if self.sorted.is_empty() {
            let position = self
                .rows
                .binary_search_by_key(&target, &self.identity)
                .ok()?;
            Some(&self.rows[position])
        } else {
            let position = self
                .sorted
                .binary_search_by_key(&target, |row| (self.identity)(row))
                .ok()?;
            Some(self.sorted[position])
        }
    }
}

#[test]
fn declaration_index_borrows_ordered_rows_and_rejects_ambiguous_ids() {
    use semantic_vocabulary::ServiceId;

    let service = |number| ServiceId::new(number).unwrap();
    let declarations = [service(1), service(3), service(17)];
    let ordered = DeclarationIndex::new(&declarations, |&id| id).unwrap();
    assert!(ordered.sorted.is_empty());
    assert_eq!(ordered.find(service(1)), Some(&declarations[0]));
    assert_eq!(ordered.find(service(3)), Some(&declarations[1]));
    assert_eq!(ordered.find(service(17)), Some(&declarations[2]));
    assert_eq!(ordered.find(service(2)), None);

    let shuffled = [service(17), service(1), service(3)];
    let indexed = DeclarationIndex::new(&shuffled, |&id| id).unwrap();
    for declaration in &shuffled {
        assert!(std::ptr::eq(
            indexed.find(*declaration).unwrap(),
            declaration
        ));
    }
    assert_eq!(indexed.find(service(2)), None);
    assert!(DeclarationIndex::new(&[service(1), service(1)], |&id| id).is_none());
    assert!(DeclarationIndex::new(&[service(3), service(1), service(3)], |&id| id).is_none());
}

pub fn validate_closed_reach_applications(module: &TerminalModule) -> Result<(), &'static str> {
    use terminal_psi::{ClosedReachArgument, TerminalIdentityIndex};

    let machines = DeclarationIndex::new(&module.machines, |machine| machine.id)
        .ok_or("closed reach machine identities are ambiguous")?;
    let services = DeclarationIndex::new(&module.interfaces.services, |service| service.id)
        .ok_or("closed reach service identities are ambiguous")?;
    let identity = |coordinate: TerminalIdentityIndex| {
        module
            .identities
            .text(coordinate)
            .filter(|text| !text.is_empty())
            .ok_or("closed reach has an invalid or empty identity")
    };
    let service_identity = |service| identity(services.find(service)?.identity).ok();
    let row = |row: &[semantic_vocabulary::ServiceId]| -> Result<(), &'static str> {
        if row.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err("closed reach service row is not strictly ordered");
        }
        for &service in row {
            let declaration = services
                .find(service)
                .ok_or("closed reach has an unknown service")?;
            if declaration
                .parents
                .iter()
                .any(|parent| row.binary_search(parent).is_err())
            {
                return Err("closed reach service row lost its parent closure");
            }
        }
        Ok(())
    };
    let mut invocations = Vec::new();
    let mut occurrences = BinderOccurrences::default();
    let mut seen_operations = arena::IdSet::<semantic_vocabulary::OperationId>::new();
    for machine in &module.machines {
        seen_operations.clear();
        for operation in machine.operations() {
            if !seen_operations.insert(operation.id) {
                return Err("closed reach owner operation identities are ambiguous");
            }
            if operation.static_reach_binding.is_some()
                && operation.kind.module_invocation().is_none()
            {
                return Err("closed reach marker is not an ordinary module invocation");
            }
        }
        invocations.clear();
        invocations.extend(machine.module_invocations());
        if invocations.len() > 1 && !invocations.is_sorted_by_key(|invocation| invocation.site) {
            invocations.sort_unstable_by_key(|invocation| invocation.site);
        }
        if invocations
            .windows(2)
            .any(|pair| pair[0].site == pair[1].site)
        {
            return Err("closed reach invocation identities are ambiguous");
        }
        let declaration = machine
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.specialization.as_ref());
        let Some(application) = machine.closed_reach_application.as_ref() else {
            if declaration.is_some() {
                return Err("checked specialization has no retained application");
            }
            if invocations
                .iter()
                .any(|invocation| invocation.static_reach_binding.is_some())
            {
                return Err("closed reach invocation marker has no retained application");
            }
            continue;
        };
        identity(application.template_identity)?;
        if application.template_commitment == [0; 32]
            || application.specialization_commitment == [0; 32]
            || declaration.map(|specialization| specialization.commitment)
                != Some(application.specialization_commitment)
        {
            return Err("closed reach application differs from its checked declaration commitment");
        }
        if declaration.map(|specialization| specialization.template_semantic_declaration)
            != Some(application.template_identity)
        {
            return Err("closed reach application differs from its checked template identity");
        }
        match (
            declaration.and_then(|declaration| declaration.capture.as_ref()),
            &application.capture,
        ) {
            (None, None) => {}
            (Some(expected), Some(capture))
                if expected.template_identity == capture.template_identity
                    && expected.template_commitment == capture.template_commitment
                    && expected.specialization_commitment == capture.specialization_commitment =>
            {
                identity(expected.template_identity)?;
            }
            _ => {
                return Err(
                    "closed reach capture differs from its independent checked declaration",
                );
            }
        }
        validate_telescope(&application.parameter_kinds, &application.telescope)?;
        if application.capture.is_none()
            && application.telescope.iter().all(|parameter| {
                matches!(
                    parameter,
                    ClosedReachParameter::Type { .. } | ClosedReachParameter::Const { .. }
                )
            })
        {
            validate_machine_application_arguments(module, machine)?;
        }
        if let Some(capture) = &application.capture {
            validate_telescope(&capture.parameter_kinds, &capture.telescope)?;
            identity(capture.template_identity)?;
            if capture.template_commitment == [0; 32]
                || capture.specialization_commitment == [0; 32]
            {
                return Err("closed reach capture lost its checked application commitment");
            }
        }
        let write_path = |formal, fields: &[semantic_vocabulary::StructuralFieldId]| {
            crate::borrowed_storage::portable_write_path(module, &machine.contract, formal, fields)
        };
        let ([may_suspend, may_block, may_trap, may_abort, may_diverge], derived_writes) =
            validate_operational_contract(
                application.template_base_commitment,
                application.template_commitment,
                application,
                &application.suspension_dependency,
                &application.blocking_dependency,
                &application.crash_dependencies,
                &application.termination_dependency,
                &application.write_frame_dependency,
                service_identity,
                write_path,
            )?;
        let published = machine
            .declaration
            .as_ref()
            .ok_or("closed callback application lost its checked public declaration")?;
        let published_crashes = crate::static_reach::crash_flags(&machine.crash_routes);
        let published_may_diverge =
            machine.contract.termination != semantic_vocabulary::Termination::Terminates;
        if may_suspend != published.published_may_suspend
            || may_block != published.published_may_block
            || [may_trap, may_abort] != published_crashes
            || may_diverge != published_may_diverge
        {
            return Err(
                "closed callback substitution differs from its published operational contract",
            );
        }
        if application.write_frame_dependency.is_some()
            && derived_writes != machine.contract.published_writes
        {
            return Err(
                "closed callback write-frame substitution differs from its published write frame",
            );
        }
        let has_parameterized_operational_dependency =
            !application.suspension_dependency.parameters.is_empty()
                || !application.blocking_dependency.parameters.is_empty()
                || !application.crash_dependencies[0].parameters.is_empty()
                || !application.crash_dependencies[1].parameters.is_empty()
                || !application.termination_dependency.parameters.is_empty();
        if invocations
            .iter()
            .any(|call| call.static_reach_binding.is_some())
            || !application.forwarded_calls.is_empty()
            || !application.forwarded_boundary_calls.is_empty()
            || has_parameterized_operational_dependency
        {
            super::operational_dependencies::validate_body(module, machine, application)?;
            validate_write_frame_body(module, machine, application)?;
        }
        if let Some(capture) = &application.capture {
            validate_operational_contract(
                capture.template_base_commitment,
                capture.template_commitment,
                // The capture's template still owns the method binders.
                // A closed method supplies those after its capture prefix.
                application,
                &capture.suspension_dependency,
                &capture.blocking_dependency,
                &capture.crash_dependencies,
                &capture.termination_dependency,
                &capture.write_frame_dependency,
                service_identity,
                write_path,
            )?;
        }
        row(&application.reach_dependency.concrete)?;
        row(&machine.published_service_ceiling)?;
        for parameter in application.parameters() {
            match parameter {
                ClosedReachParameter::Type { argument }
                | ClosedReachParameter::Proposition { argument }
                    if argument.is_empty() =>
                {
                    return Err("closed reach telescope has an empty argument");
                }
                ClosedReachParameter::Machine(binding) => {
                    identity(binding.selected_identity)?;
                    if binding.selected_contract_commitment == [0; 32]
                        || binding
                            .nominal_requirement
                            .as_deref()
                            .is_some_and(str::is_empty)
                    {
                        return Err("closed reach machine binder lost its public contract");
                    }
                    if binding.requirement_parameter_kinds.len()
                        != binding.requirement_arguments.len()
                        || binding
                            .requirement_parameter_kinds
                            .iter()
                            .any(|kind| *kind > 5)
                        || (binding.nominal_requirement.is_none()
                            && !binding.requirement_arguments.is_empty())
                    {
                        return Err("closed reach requirement lost its full declaration telescope");
                    }
                    for argument in &binding.requirement_arguments {
                        identity(*argument)?;
                    }
                    if (binding.selected_may_suspend && !binding.upper_bound_may_suspend)
                        || (binding.selected_may_block && !binding.upper_bound_may_block)
                    {
                        return Err(
                            "selected callback operational contract exceeds its requirement bound",
                        );
                    }
                    // effects.md: per-cause crash bounds admit only selections
                    // whose published crash routes stay within each permitted
                    // cause (`[false, false]` is `crashes none`).
                    if (binding.selected_crashes[0] && !binding.upper_bound_crashes[0])
                        || (binding.selected_crashes[1] && !binding.upper_bound_crashes[1])
                    {
                        return Err("selected callback crash routes exceed its requirement bound");
                    }
                    if !binding.selected_terminates && binding.upper_bound_terminates {
                        return Err(
                            "selected callback omits `terminates`, and its requirement promises termination",
                        );
                    }
                    row(&binding.selected_reach)?;
                    if let Some(writes) = &binding.selected_writes
                        && !terminal_psi::is_normalized_write_frame_paths(writes)
                    {
                        return Err("closed reach selected write frame is not normalized");
                    }
                    if let Some(upper_bound) = &binding.upper_bound {
                        row(upper_bound)?;
                        if binding
                            .selected_reach
                            .iter()
                            .any(|service| upper_bound.binary_search(service).is_err())
                        {
                            return Err(
                                "closed reach selected contract exceeds its requirement bound",
                            );
                        }
                    }
                    if let Some(callee) = binding.callee {
                        let callee = machines
                            .find(callee)
                            .ok_or("closed reach selected callee is absent")?;
                        if !callee.declaration.as_ref().is_some_and(|decl| {
                            decl.matches_selection(
                                binding.selected_identity,
                                &binding.selected_contract_commitment,
                            )
                        }) || callee.published_service_ceiling != binding.selected_reach
                            || !callee.declaration.as_ref().is_some_and(|declaration| {
                                declaration.published_may_suspend == binding.selected_may_suspend
                                    && declaration.published_may_block == binding.selected_may_block
                            })
                            || crate::static_reach::crash_flags(&callee.crash_routes)
                                != binding.selected_crashes
                            || (callee.contract.termination
                                == semantic_vocabulary::Termination::Terminates)
                                != binding.selected_terminates
                            || callee.contract.published_writes != binding.selected_writes
                        {
                            return Err(
                                "closed reach selection differs from its retained callee contract",
                            );
                        }
                    }
                    if let Some(schema) = &binding.schema {
                        identity(schema.template_identity)?;
                        if schema.template_commitment == [0; 32] {
                            return Err("closed reach schema has an empty template commitment");
                        }
                    }
                }
                ClosedReachParameter::Type { .. }
                | ClosedReachParameter::Const { .. }
                | ClosedReachParameter::Proposition { .. } => {}
            }
        }
        if application
            .reach_dependency
            .parameters
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
        {
            return Err("closed reach dependency binders are not strictly ordered");
        }
        if application
            .forwarded_calls
            .windows(2)
            .any(|pair| pair[0].site >= pair[1].site)
        {
            return Err("closed forwarded call occurrences are not strictly ordered");
        }
        // The sorted dependency row bounds every lookup. Cap its last
        // position by the actual telescope before sizing scratch.
        let dependency_limit = application
            .reach_dependency
            .parameters
            .last()
            .map_or(0, |&binder| (binder as usize).saturating_add(1));
        occurrences.reset(dependency_limit.min(application.parameter_count()));
        for call in &application.forwarded_calls {
            if call.bindings.is_empty()
                || call.bindings.windows(2).any(|pair| pair[0].0 >= pair[1].0)
            {
                return Err("closed forwarded call bindings are empty or not strictly ordered");
            }
            let valid_site = invocations.iter().any(|invocation| {
                let invocation_site = match invocation.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                invocation_site == call.site
                    && invocation.inputs.callee == call.callee
                    && invocation.static_reach_binding.is_none()
            }) || machine.call_formations.iter().any(|formation| {
                formation.site == call.site && formation.tail_callee == Some(call.callee)
            });
            if !valid_site {
                return Err("closed forwarded call has no exact owner invocation");
            }
            let callee = machines
                .find(call.callee)
                .ok_or("closed forwarded call callee is absent")?;
            let callee_app = callee
                .closed_reach_application
                .as_ref()
                .ok_or("closed forwarded call callee has no retained application")?;
            for &(callee_binder, caller_binder) in &call.bindings {
                let Some(ClosedReachParameter::Machine(callee_binding)) =
                    callee_app.parameter(callee_binder)
                else {
                    return Err("closed forwarded call callee binder is outside its telescope");
                };
                let Some(ClosedReachParameter::Machine(caller_binding)) =
                    application.parameter(caller_binder)
                else {
                    return Err("closed forwarded call caller binder is outside its telescope");
                };
                if identity(callee_binding.selected_identity)?
                    != identity(caller_binding.selected_identity)?
                    || callee_binding.selected_contract_commitment
                        != caller_binding.selected_contract_commitment
                {
                    return Err("closed forwarded call changed its selected callback contract");
                }
                occurrences.record(caller_binder);
            }
        }
        if application
            .forwarded_boundary_calls
            .windows(2)
            .any(|pair| pair[0].site >= pair[1].site)
        {
            return Err("closed forwarded boundary call occurrences are not strictly ordered");
        }
        for call in &application.forwarded_boundary_calls {
            if call.bindings.is_empty()
                || call.bindings.windows(2).any(|pair| pair[0].0 >= pair[1].0)
            {
                return Err(
                    "closed forwarded boundary call bindings are empty or not strictly ordered",
                );
            }
            let valid_site = machine.boundary_invocations().any(|invocation| {
                let invocation_site = match invocation.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                invocation_site == call.site && invocation.boundary == call.boundary
            });
            if !valid_site {
                return Err("closed forwarded boundary call has no exact owner invocation");
            }
            let boundary = module
                .boundary_machine(call.boundary)
                .ok_or("closed forwarded boundary call target is absent")?;
            let checked = boundary
                .declaration
                .as_ref()
                .ok_or("closed forwarded boundary call target has no checked callable")?;
            if checked.operational_dependencies.is_none() {
                return Err(
                    "closed forwarded boundary call target has no delegated operational dependencies",
                );
            }
            for &(boundary_arg, caller_binder) in &call.bindings {
                let Some(terminal_psi::ClosedReachArgument::Machine {
                    identity: target_identity,
                    contract_commitment: target_commitment,
                }) = checked.method_arguments.get(boundary_arg as usize)
                else {
                    return Err(
                        "closed forwarded boundary call binder is not a machine method argument",
                    );
                };
                let Some(ClosedReachParameter::Machine(caller_binding)) =
                    application.parameter(caller_binder)
                else {
                    return Err(
                        "closed forwarded boundary call caller binder is outside its telescope",
                    );
                };
                if identity(*target_identity)? != identity(caller_binding.selected_identity)?
                    || *target_commitment != caller_binding.selected_contract_commitment
                {
                    return Err(
                        "closed forwarded boundary call changed its selected callback contract",
                    );
                }
                occurrences.record(caller_binder);
            }
        }
        for call in &application.calls {
            occurrences.record(call.binder);
        }
        let union = application.reach_dependency.evaluate(|dependency| {
            let Some(ClosedReachParameter::Machine(binding)) = application.parameter(dependency)
            else {
                return Err("closed reach dependency is outside its machine telescope");
            };
            if binding.nominal_requirement.is_none() && !occurrences.contains(dependency) {
                return Err("closed reach structural dependency has no exact call occurrence");
            }
            Ok(binding.selected_reach.as_slice())
        })?;
        if union != machine.published_service_ceiling {
            return Err("closed reach finite union differs from its published service row");
        }
        if application
            .calls
            .windows(2)
            .any(|pair| pair[0].site >= pair[1].site)
        {
            return Err("closed reach call occurrences are not strictly ordered");
        }
        for call in &application.calls {
            let invocation = invocations
                .binary_search_by_key(&call.site, |inv| inv.site)
                .ok()
                .map(|pos| &invocations[pos])
                .ok_or("closed reach call has no exact owner invocation")?;
            if invocation.static_reach_binding != Some(call.binder) {
                return Err("closed reach call differs from its invocation binder marker");
            }
            let Some(ClosedReachParameter::Machine(binding)) = application.parameter(call.binder)
            else {
                return Err("closed reach call is outside its machine telescope");
            };
            let callee = invocation.inputs.callee;
            match (&binding.schema, &call.application) {
                (None, None) if binding.callee == Some(callee) => {}
                (Some(schema), Some(expected)) if expected.callee == callee => {
                    let selected = machines
                        .find(callee)
                        .ok_or("closed reach schema callee is absent")?;
                    let selected = selected
                        .closed_reach_application
                        .as_ref()
                        .ok_or("closed reach schema callee lost its retained application")?;
                    if identity(schema.template_identity)? != identity(selected.template_identity)?
                        || schema.template_commitment != selected.template_commitment
                        || expected.specialization_commitment != selected.specialization_commitment
                        || expected.arguments.len() != selected.telescope.len()
                    {
                        return Err(
                            "closed reach schema call differs from its exact retained application",
                        );
                    }
                    for (argument, parameter) in expected.arguments.iter().zip(&selected.telescope)
                    {
                        let coordinate = match argument {
                            ClosedReachArgument::Type(identity)
                            | ClosedReachArgument::Const(identity)
                            | ClosedReachArgument::Proposition(identity) => *identity,
                            ClosedReachArgument::Machine {
                                identity,
                                contract_commitment,
                            } => {
                                if *contract_commitment == [0; 32] {
                                    return Err(
                                        "closed reach call tuple has an empty machine contract",
                                    );
                                }
                                *identity
                            }
                            ClosedReachArgument::Conformance {
                                identity: coordinate,
                                value,
                            } => {
                                identity(*value)?;
                                *coordinate
                            }
                        };
                        identity(coordinate)?;
                        if !crate::calls::closed_conformances::argument_matches(
                            module, argument, parameter,
                        ) {
                            return Err(
                                "closed reach call tuple differs from its retained telescope",
                            );
                        }
                    }
                }
                _ => return Err("closed reach direct call lost its exact selection or schema"),
            }
        }
        for invocation in &invocations {
            if let Some(binder) = invocation.static_reach_binding {
                let call = application
                    .calls
                    .binary_search_by_key(&invocation.site, |call| call.site)
                    .ok()
                    .and_then(|position| application.calls.get(position));
                if !call.is_some_and(|call| call.binder == binder) {
                    return Err("closed reach invocation marker has no exact call occurrence");
                }
            }
        }
    }
    Ok(())
}
