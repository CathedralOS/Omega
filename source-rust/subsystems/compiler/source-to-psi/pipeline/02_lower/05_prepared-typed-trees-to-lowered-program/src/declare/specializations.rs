use super::*;

#[derive(Default)]
pub(crate) struct TemplateCommitments {
    entries: Vec<((u32, u32), Result<Option<[u8; 32]>, &'static str>)>,
    slots: Vec<Option<usize>>,
}

impl TemplateCommitments {
    const INLINE_LIMIT: usize = 16;

    fn key(symbol: SymbolHandle) -> (u32, u32) {
        (symbol.arena_index(), symbol.generation())
    }

    fn key_hash(key: (u32, u32)) -> usize {
        let arena_bits = u64::from(key.0);
        let generation_bits = u64::from(key.1);
        let mut mixed = arena_bits ^ (generation_bits << 17) ^ (generation_bits >> 11);
        mixed ^= mixed >> 30;
        mixed ^= (mixed & 0xFFFF_FFFF) << 27;
        mixed ^= mixed >> 31;
        mixed as usize
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, (entry_key, _)) in self.entries.iter().enumerate() {
            let mut slot_index = Self::key_hash(*entry_key) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }

    fn find_entry_index(&self, key: (u32, u32)) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == key);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            let entry_index = self.slots[slot_index]?;
            if self.entries[entry_index].0 == key {
                return Some(entry_index);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    pub(crate) fn get(
        &self,
        symbol: &SymbolHandle,
    ) -> Option<&Result<Option<[u8; 32]>, &'static str>> {
        self.get_key(Self::key(*symbol))
    }

    fn get_key(&self, key: (u32, u32)) -> Option<&Result<Option<[u8; 32]>, &'static str>> {
        self.find_entry_index(key)
            .map(|entry_index| &self.entries[entry_index].1)
    }

    pub(crate) fn contains_key(&self, symbol: &SymbolHandle) -> bool {
        self.find_entry_index(Self::key(*symbol)).is_some()
    }

    pub(crate) fn insert(
        &mut self,
        symbol: SymbolHandle,
        commitment: Result<Option<[u8; 32]>, &'static str>,
    ) {
        self.insert_key(Self::key(symbol), commitment);
    }

    fn insert_key(&mut self, key: (u32, u32), commitment: Result<Option<[u8; 32]>, &'static str>) {
        if self.slots.is_empty() {
            if let Some(entry_index) = self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == key)
            {
                self.entries[entry_index].1 = commitment;
                return;
            }
            self.entries.push((key, commitment));
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return;
        }
        if (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(entry_index) => {
                    if self.entries[entry_index].0 == key {
                        self.entries[entry_index].1 = commitment;
                        return;
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    self.entries.push((key, commitment));
                    self.slots[slot_index] = Some(entry_index);
                    return;
                }
            }
        }
    }
}

pub(crate) fn close_specializations(
    bases: &TemplateCommitments,
    applications: Vec<(MachineId, PreparedApplication)>,
    closure: &mut Elaboration,
) -> terminal_check_tables::Checked<()> {
    if applications.is_empty() {
        return Ok(());
    }
    let (polymorphic, direct): (Vec<_>, Vec<_>) =
        applications.into_iter().partition(|(_, application)| {
            application.telescope.iter().any(|parameter| {
                matches!(
                    parameter,
                    PreparedParameter::Machine {
                        template: Some(_),
                        ..
                    }
                )
            })
        });
    for wave in [direct, polymorphic] {
        if !wave.is_empty() {
            close_specialization_wave(bases, wave, closure).map_err(
                |SpecializationError(owner, reason)| reason.into_refusal(owner, closure),
            )?;
        }
    }
    Ok(())
}

struct SpecializationError(MachineId, HeaderError);

impl From<(MachineId, &'static str)> for SpecializationError {
    fn from((owner, reason): (MachineId, &'static str)) -> Self {
        Self(owner, reason.into())
    }
}

fn close_specialization_wave(
    bases: &TemplateCommitments,
    applications: Vec<(MachineId, PreparedApplication)>,
    closure: &mut Elaboration,
) -> Result<(), SpecializationError> {
    let mut chosen = applications
        .iter()
        .flat_map(|(_, application)| {
            application
                .telescope
                .iter()
                .filter_map(|parameter| match parameter {
                    PreparedParameter::Machine {
                        selected,
                        template: None,
                        ..
                    } => Some(*selected),
                    _ => None,
                })
        })
        .collect::<Vec<_>>();
    if chosen.len() > 1 {
        if !chosen.is_sorted() {
            chosen.sort_unstable();
        }
        chosen.dedup();
    }
    let mut selections = if chosen.is_empty() {
        Vec::new()
    } else {
        closure
            .module
            .machines
            .iter()
            .filter_map(|machine| {
                let declaration = machine.declaration.as_ref()?;
                chosen
                    .binary_search(&declaration.semantic_declaration)
                    .ok()?;
                Some((
                    declaration.semantic_declaration,
                    ReachSelection {
                        callee: Some(machine.id),
                        contract: declaration.contract,
                        reach: machine.published_service_ceiling.clone(),
                        writes: machine.contract.published_writes.clone(),
                        may_suspend: declaration.published_may_suspend,
                        may_block: declaration.published_may_block,
                        crashes: terminal_semantics::static_reach::crash_flags(
                            &machine.crash_routes,
                        ),
                        terminates: machine.contract.termination
                            == semantic_vocabulary::Termination::Terminates,
                        schema: None,
                    },
                ))
            })
            .collect::<Vec<_>>()
    };
    let mut schema_chosen = applications
        .iter()
        .flat_map(|(_, application)| {
            application
                .telescope
                .iter()
                .filter_map(|parameter| match parameter {
                    PreparedParameter::Machine {
                        selected,
                        template: Some(template),
                        ..
                    } => Some((*selected, *template)),
                    _ => None,
                })
        })
        .collect::<Vec<_>>();
    if schema_chosen.len() > 1 {
        if !schema_chosen.is_sorted_by_key(|(selected, _)| *selected) {
            schema_chosen.sort_unstable_by_key(|(selected, _)| *selected);
        }
        schema_chosen.dedup_by_key(|(selected, _)| *selected);
    }
    let closed_reach_machines: Vec<_> = if !schema_chosen.is_empty() {
        let mut entries: Vec<_> = closure
            .module
            .machines
            .iter()
            .enumerate()
            .filter_map(|(machine_slot, machine)| {
                machine
                    .closed_reach_application
                    .as_ref()
                    .map(|app| (app.template_identity, machine_slot))
            })
            .collect();
        if entries.len() > 1 && !entries.is_sorted() {
            entries.sort_unstable();
        }
        entries
    } else {
        Vec::new()
    };
    for (selected, template) in schema_chosen {
        let start = closed_reach_machines.partition_point(|&(identity, _)| identity < selected);
        let mut instances = closed_reach_machines[start..]
            .iter()
            .take_while(|&&(identity, _)| identity == selected)
            .map(|&(_, machine_slot)| &closure.module.machines[machine_slot]);
        let selection = if let Some(first) = instances.next() {
            let first_app = first
                .closed_reach_application
                .as_ref()
                .expect("filtered for closed_reach_application");
            let template_commitment = first_app.template_commitment;
            let mut reach = first.published_service_ceiling.clone();
            let first_decl = first.declaration.as_ref();
            let mut may_suspend = first_decl.is_some_and(|decl| decl.published_may_suspend);
            let mut may_block = first_decl.is_some_and(|decl| decl.published_may_block);
            let mut crashes = terminal_semantics::static_reach::crash_flags(&first.crash_routes);
            let mut terminates =
                first.contract.termination == semantic_vocabulary::Termination::Terminates;
            let mut all_writes_empty = first
                .contract
                .published_writes
                .as_ref()
                .is_some_and(Vec::is_empty);
            for instance in instances {
                let app = instance
                    .closed_reach_application
                    .as_ref()
                    .expect("filtered for closed_reach_application");
                if app.template_commitment != template_commitment {
                    return Err((
                        instance.id,
                        "polymorphic callback instances disagree on their template commitment",
                    )
                        .into());
                }
                reach.extend_from_slice(&instance.published_service_ceiling);
                if let Some(decl) = instance.declaration.as_ref() {
                    may_suspend |= decl.published_may_suspend;
                    may_block |= decl.published_may_block;
                }
                let instance_crashes =
                    terminal_semantics::static_reach::crash_flags(&instance.crash_routes);
                crashes[0] |= instance_crashes[0];
                crashes[1] |= instance_crashes[1];
                terminates &=
                    instance.contract.termination == semantic_vocabulary::Termination::Terminates;
                all_writes_empty &= instance
                    .contract
                    .published_writes
                    .as_ref()
                    .is_some_and(Vec::is_empty);
            }
            if reach.len() > 1 {
                if !reach.is_sorted() {
                    reach.sort_unstable();
                }
                reach.dedup();
            }
            ReachSelection {
                callee: None,
                contract: template_commitment,
                reach,
                writes: all_writes_empty.then(Vec::new),
                may_suspend,
                may_block,
                crashes,
                terminates,
                schema: Some(terminal_psi::ClosedReachSchema {
                    template_identity: selected,
                    template_commitment,
                }),
            }
        } else if let Some(Ok(Some(base))) = bases.get(&template).copied() {
            ReachSelection {
                callee: None,
                contract: base,
                reach: Vec::new(),
                writes: Some(Vec::new()),
                may_suspend: false,
                may_block: false,
                crashes: [false, false],
                terminates: true,
                schema: Some(terminal_psi::ClosedReachSchema {
                    template_identity: selected,
                    template_commitment: base,
                }),
            }
        } else {
            continue;
        };
        selections.push((selected, selection));
    }
    if selections.len() > 1 && !selections.is_sorted_by_key(|(identity, _)| *identity) {
        selections.sort_unstable_by_key(|(identity, _)| *identity);
    }
    struct StagedApplication {
        owner: MachineId,
        template_base_commitment: [u8; 32],
        enclosing_capture: bool,
        authored_terminates: bool,
        parameter_kinds: Vec<u8>,
        telescope: Vec<ClosedReachParameter>,
        calls: Vec<terminal_psi::ClosedReachCall>,
        forwarded_calls: Vec<terminal_psi::ClosedForwardedCall>,
        reach: terminal_psi::ContractDependency<Vec<semantic_vocabulary::ServiceId>, Vec<u32>>,
        operational: [terminal_psi::ContractDependency<bool, Vec<u32>>; 5],
        write_frame: terminal_psi::ClosedWriteFrameDependency,
    }

    let mut staged = Vec::with_capacity(applications.len());
    let mut identities = std::mem::take(&mut closure.module.identities).into_builder();
    for (owner, application) in applications {
        let result: Result<Option<StagedApplication>, HeaderError> = (|| {
            let machine = closure
                .module
                .machine(owner)
                .ok_or("a prepared application has no exact emitted owner")?;
            let Some(template_base_commitment) = bases
                .get(&application.template)
                .copied()
                .ok_or("a checked specialization has no prepared template contract")??
            else {
                // The template's own failed check form reports its reason and
                // prevents the compilation from reaching publication.
                return Ok(None);
            };
            if application.telescope.iter().any(|parameter| {
                matches!(
                    parameter,
                    PreparedParameter::Machine {
                        template: Some(template),
                        ..
                    } if matches!(bases.get(template), Some(Ok(None)))
                )
            }) {
                // The polymorphic callback's own failed check form reports its
                // reason and prevents the compilation from reaching publication.
                return Ok(None);
            }
            let telescope = application
                .telescope
                .into_iter()
                .map(|parameter| parameter.close(&selections))
                .collect::<Result<Vec<_>, _>>()?;
            let mut calls = Vec::new();
            for invocation in machine.module_invocations() {
                let Some(binder) = invocation.static_reach_binding else {
                    continue;
                };
                let Some(ClosedReachParameter::Machine(binding)) = telescope.get(binder as usize)
                else {
                    return Err(
                        "a static callback invocation lost its exact application binder".into(),
                    );
                };
                let call_application = if let Some(schema) = &binding.schema {
                    let callee = closure
                        .module
                        .machine(invocation.inputs.callee)
                        .ok_or("a polymorphic callback invocation names an absent callee")?;
                    let selected = callee.closed_reach_application.as_ref().ok_or_else(|| {
                        closure
                            .undeclared
                            .iter()
                            .find(|(machine, _)| *machine == invocation.inputs.callee)
                            .map_or(
                                "a polymorphic callback callee has no retained application",
                                |(_, reason)| *reason,
                            )
                    })?;
                    if selected.template_identity != schema.template_identity
                        || selected.template_commitment != schema.template_commitment
                    {
                        return Err(
                            "a polymorphic callback invocation differs from its template schema"
                                .into(),
                        );
                    }
                    let arguments = selected
                        .telescope
                        .iter()
                        .map(|parameter| match parameter {
                            ClosedReachParameter::Type { argument } => {
                                Ok(terminal_psi::ClosedReachArgument::Type(
                                    identities.intern(argument),
                                ))
                            }
                            ClosedReachParameter::Const { argument } => {
                                let text = argument.index_identity().ok_or(
                                    "a polymorphic callback const argument has no identity",
                                )?;
                                Ok(terminal_psi::ClosedReachArgument::Const(
                                    identities.intern(&text),
                                ))
                            }
                            ClosedReachParameter::Proposition { argument } => {
                                Ok(terminal_psi::ClosedReachArgument::Proposition(
                                    identities.intern(argument),
                                ))
                            }
                            ClosedReachParameter::Machine(nested) => {
                                Ok(terminal_psi::ClosedReachArgument::Machine {
                                    identity: nested.selected_identity,
                                    contract_commitment: nested.selected_contract_commitment,
                                })
                            }
                        })
                        .collect::<Result<Vec<_>, &'static str>>()?;
                    Some(terminal_psi::ClosedReachCallApplication {
                        callee: invocation.inputs.callee,
                        specialization_commitment: selected.specialization_commitment,
                        arguments,
                    })
                } else {
                    if binding.callee != Some(invocation.inputs.callee) {
                        return Err(
                            "a static callback invocation changed its selected machine".into()
                        );
                    }
                    None
                };
                calls.push(terminal_psi::ClosedReachCall {
                    site: invocation.site,
                    binder,
                    application: call_application,
                });
            }
            if calls.len() > 1 && !calls.is_sorted_by_key(|call| call.site) {
                calls.sort_unstable_by_key(|call| call.site);
            }
            let mut forwarded_calls = application.forwarded_calls;
            if forwarded_calls.len() > 1 && !forwarded_calls.is_sorted_by_key(|call| call.site) {
                forwarded_calls.sort_unstable_by_key(|call| call.site);
            }
            let authored_terminates = application.authored_terminates;
            Ok(Some(StagedApplication {
                owner,
                template_base_commitment,
                enclosing_capture: application.enclosing_capture,
                authored_terminates,
                parameter_kinds: application.parameter_kinds,
                telescope,
                calls,
                forwarded_calls,
                reach: Default::default(),
                operational: [
                    false.into(),
                    false.into(),
                    false.into(),
                    false.into(),
                    (!authored_terminates).into(),
                ],
                write_frame: Some(terminal_psi::ContractDependency::default()),
            }))
        })();
        match result {
            Ok(Some(entry)) => staged.push(entry),
            Ok(None) => {}
            Err(reason) => {
                closure.module.identities = identities.build();
                return Err(SpecializationError(owner, reason));
            }
        }
    }
    closure.module.identities = identities.build();
    if staged.is_empty() {
        return Ok(());
    }
    if staged.len() > 1 && !staged.is_sorted_by_key(|entry| entry.owner) {
        staged.sort_unstable_by_key(|entry| entry.owner);
    }
    // Keep only forwarded calls targeting a closed specialized machine in this
    // module and ensure their binder bindings match exact machine parameters.
    let staged_owners: Vec<MachineId> = staged.iter().map(|entry| entry.owner).collect();
    for entry in &mut staged {
        entry
            .forwarded_calls
            .retain(|call| staged_owners.binary_search(&call.callee).is_ok());
    }
    // Derive reach, suspension, and blocking dependencies in one unified
    // fixed point across direct callback calls and forwarded wrapper calls.
    let mut fixed_reach_offsets: Vec<usize> = Vec::with_capacity(staged.len() + 1);
    let mut fixed_reach_services: Vec<semantic_vocabulary::ServiceId> = Vec::new();
    fixed_reach_offsets.push(0);
    for entry in &staged {
        let machine = closure.module.machine(entry.owner).ok_or((
            entry.owner,
            "a prepared application has no exact emitted owner",
        ))?;
        let reach_start = fixed_reach_services.len();
        if let Some(ceiling) = &machine.declared_service_reach {
            fixed_reach_services.extend_from_slice(ceiling);
        } else if !entry.forwarded_calls.is_empty() {
            // Exclude services contributed by forwarded calls from the fixed base;
            // the fixed point below re-adds their exact concrete/non-forwarded parts.
            let direct = terminal_semantics::static_reach::direct_machine_service_reach(
                &closure.module,
                machine,
            )
            .map_err(|reason| (entry.owner, reason))?;
            fixed_reach_services.extend_from_slice(&direct);
            for call in machine
                .module_invocations()
                .filter(|call| call.static_reach_binding.is_none())
            {
                let site = match call.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                if call.inputs.required_contract.is_none()
                    && entry
                        .forwarded_calls
                        .binary_search_by_key(&site, |forwarded| forwarded.site)
                        .is_ok_and(|pos| entry.forwarded_calls[pos].callee == call.inputs.callee)
                {
                    continue;
                }
                let contract = closure
                    .module
                    .invocation_machine_contract(call.inputs.callee, call.inputs.required_contract)
                    .ok_or((entry.owner, "fixed reach call has no exact public contract"))?;
                fixed_reach_services.extend_from_slice(&contract.published_service_ceiling);
            }
            let tail = &mut fixed_reach_services[reach_start..];
            if tail.len() > 1 {
                if !tail.is_sorted() {
                    tail.sort_unstable();
                }
                let mut write_slot = 1usize;
                for read_slot in 1..tail.len() {
                    if tail[read_slot] != tail[write_slot - 1] {
                        tail[write_slot] = tail[read_slot];
                        write_slot += 1;
                    }
                }
                fixed_reach_services.truncate(reach_start + write_slot);
            }
        } else {
            let fixed = terminal_semantics::static_reach::fixed_specialization_reach(
                &closure.module,
                machine,
            )
            .map_err(|reason| (entry.owner, reason))?;
            fixed_reach_services.extend_from_slice(&fixed);
        }
        fixed_reach_offsets.push(fixed_reach_services.len());
    }
    let direct_write_frames = {
        let mut callback_spans: Vec<(usize, usize)> = Vec::with_capacity(staged.len());
        let mut flat_callbacks: Vec<(semantic_vocabulary::InvocationSite, u32, MachineId)> =
            Vec::new();
        for entry in &staged {
            let machine = closure.module.machine(entry.owner).ok_or((
                entry.owner,
                "a prepared application has no exact emitted owner",
            ))?;
            let span_start = flat_callbacks.len();
            flat_callbacks.extend(machine.module_invocations().filter_map(|invocation| {
                Some((
                    invocation.site,
                    invocation.static_reach_binding?,
                    invocation.inputs.callee,
                ))
            }));
            callback_spans.push((span_start, flat_callbacks.len()));
        }
        let requests: Vec<_> = staged
            .iter()
            .zip(&callback_spans)
            .map(|(entry, &(span_start, span_end))| {
                terminal_semantics::borrowed_storage::DirectWriteFrameRequest {
                    owner: entry.owner,
                    static_callbacks: &flat_callbacks[span_start..span_end],
                    forwarded_calls: &entry.forwarded_calls,
                }
            })
            .collect();
        terminal_semantics::borrowed_storage::direct_write_frame_dependencies(
            &closure.module,
            &requests,
        )
        .map_err(|error| (error.machine.unwrap_or(staged[0].owner), error.detail))?
    };
    for (entry, direct) in staged.iter_mut().zip(&direct_write_frames) {
        entry.write_frame = direct.term.clone();
    }
    struct PreparedOwnerPropagation {
        has_declared_service_reach: bool,
        declared_crashes: Option<[bool; 2]>,
        published_ops: [bool; 5],
        fixed_ops: [bool; 5],
        base_ops: [terminal_psi::ContractDependency<bool, Vec<u32>>; 5],
        forwarded_reach_calls: Vec<(usize, usize)>,
        forwarded_ops_calls: Vec<(usize, usize)>,
        forwarded_write_callees: Vec<Option<usize>>,
    }

    let binding_upper = |binding: &terminal_psi::ClosedReachMachineBinding, axis: usize| match axis
    {
        0 => binding.upper_bound_may_suspend,
        1 => binding.upper_bound_may_block,
        2 => binding.upper_bound_crashes[0],
        3 => binding.upper_bound_crashes[1],
        _ => !binding.upper_bound_terminates,
    };
    let binding_selected =
        |binding: &terminal_psi::ClosedReachMachineBinding, axis: usize| match axis {
            0 => binding.selected_may_suspend,
            1 => binding.selected_may_block,
            2 => binding.selected_crashes[0],
            3 => binding.selected_crashes[1],
            _ => !binding.selected_terminates,
        };
    let invocation_may_diverge =
        |callee: MachineId,
         required_contract: Option<semantic_vocabulary::ContractId>,
         header: &terminal_psi::MachineContract| {
            if header.termination == semantic_vocabulary::Termination::Terminates {
                return false;
            }
            if required_contract.is_none()
                && closure
                    .module
                    .execution
                    .callables
                    .machine_envelope(callee)
                    .is_some_and(|envelope| {
                        matches!(
                            &envelope.termination,
                            terminal_psi::TerminalCallableTermination::Terminates { premises }
                                if premises.is_empty()
                        )
                    })
            {
                return false;
            }
            true
        };

    let staged_count = staged.len();
    let mut prepared_owners = Vec::with_capacity(staged_count);
    let mut reverse_caller_edges: Vec<(usize, usize)> = Vec::new();
    for (index, entry) in staged.iter().enumerate() {
        let owner = entry.owner;
        let machine = closure
            .module
            .machine(owner)
            .ok_or((owner, "a prepared application has no exact emitted owner"))?;
        let has_declared_service_reach = machine.declared_service_reach.is_some();
        let mut forwarded_reach_calls = Vec::new();
        if !has_declared_service_reach {
            for (forwarded_pos, forwarded) in entry.forwarded_calls.iter().enumerate() {
                if let Ok(callee_idx) = staged_owners.binary_search(&forwarded.callee) {
                    forwarded_reach_calls.push((callee_idx, forwarded_pos));
                    reverse_caller_edges.push((callee_idx, index));
                }
            }
        }
        let mut base_ops: [terminal_psi::ContractDependency<bool, Vec<u32>>; 5] =
            Default::default();
        let own_crashes = terminal_semantics::static_reach::direct_machine_crashes(machine);
        let mut fixed_ops = [false, false, own_crashes[0], own_crashes[1], false];
        let mut forwarded_ops_calls = Vec::new();
        for call in machine.module_invocations() {
            if let Some(binder) = call.static_reach_binding {
                let Some(ClosedReachParameter::Machine(binding)) =
                    entry.telescope.get(binder as usize)
                else {
                    return Err((owner, "worker call lost its declared callable binder").into());
                };
                for (axis, base_axis) in base_ops.iter_mut().enumerate() {
                    if binding_upper(binding, axis) {
                        base_axis.insert_parameter(binder);
                    }
                }
            } else {
                let site = match call.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                if call.inputs.required_contract.is_none()
                    && let Ok(pos) = entry
                        .forwarded_calls
                        .binary_search_by_key(&site, |forwarded| forwarded.site)
                    && entry.forwarded_calls[pos].callee == call.inputs.callee
                {
                    let callee_idx = staged_owners
                        .binary_search(&call.inputs.callee)
                        .map_err(|_| (owner, "forwarded callee lost its closed row"))?;
                    forwarded_ops_calls.push((callee_idx, pos));
                    reverse_caller_edges.push((callee_idx, index));
                } else {
                    let header = closure
                        .module
                        .invocation_machine_contract(
                            call.inputs.callee,
                            call.inputs.required_contract,
                        )
                        .ok_or((owner, "fixed call has no public operational contract"))?;
                    let crashes =
                        terminal_semantics::static_reach::crash_flags(&header.crash_routes);
                    fixed_ops[0] |= header.published_may_suspend;
                    fixed_ops[1] |= header.published_may_block;
                    fixed_ops[2] |= crashes[0];
                    fixed_ops[3] |= crashes[1];
                    fixed_ops[4] |= invocation_may_diverge(
                        call.inputs.callee,
                        call.inputs.required_contract,
                        header,
                    );
                }
            }
        }
        for formation in &machine.call_formations {
            let Some(callee) = formation.tail_callee else {
                continue;
            };
            if let Ok(pos) = entry
                .forwarded_calls
                .binary_search_by_key(&formation.site, |forwarded| forwarded.site)
                && entry.forwarded_calls[pos].callee == callee
            {
                let callee_idx = staged_owners
                    .binary_search(&callee)
                    .map_err(|_| (owner, "forwarded tail callee lost its closed row"))?;
                forwarded_ops_calls.push((callee_idx, pos));
                reverse_caller_edges.push((callee_idx, index));
            } else {
                let header = closure
                    .module
                    .machine(callee)
                    .ok_or((owner, "tail call has no public operational contract"))?;
                let crashes = terminal_semantics::static_reach::crash_flags(&header.crash_routes);
                fixed_ops[0] |= header.published_may_suspend;
                fixed_ops[1] |= header.published_may_block;
                fixed_ops[2] |= crashes[0];
                fixed_ops[3] |= crashes[1];
                if callee != owner {
                    fixed_ops[4] |= invocation_may_diverge(callee, None, &header.contract);
                }
            }
        }
        for call in machine.boundary_invocations() {
            let boundary = closure
                .module
                .boundary_machine(call.boundary)
                .ok_or((owner, "boundary call has no public contract"))?;
            let crashes = terminal_semantics::static_reach::crash_flags(&boundary.crash_routes);
            if let Some(header) = closure
                .module
                .execution
                .callables
                .boundary_envelope(call.boundary)
            {
                fixed_ops[0] |= header.suspends;
                fixed_ops[1] |= header.blocks;
                fixed_ops[4] |= !matches!(
                    header.termination,
                    terminal_psi::TerminalCallableTermination::Terminates { .. }
                );
            } else if terminal_semantics::static_reach::is_generated_accessor_boundary(
                &closure.module,
                call.boundary,
            ) {
                fixed_ops[4] |= !boundary.unconditional_termination;
            } else {
                return Err((owner, "boundary call has no public operational contract").into());
            }
            fixed_ops[2] |= crashes[0];
            fixed_ops[3] |= crashes[1];
        }
        for call in machine.callable_invocations() {
            let contract = closure
                .module
                .execution
                .callables
                .contract(call.inputs.contract)
                .ok_or((owner, "runtime call has no public operational contract"))?;
            let crashes =
                terminal_semantics::static_reach::crash_flags(&contract.proof.crash_routes);
            fixed_ops[0] |= contract.envelope.suspends;
            fixed_ops[1] |= contract.envelope.blocks;
            fixed_ops[2] |= crashes[0];
            fixed_ops[3] |= crashes[1];
            fixed_ops[4] |= !matches!(
                contract.envelope.termination,
                terminal_psi::TerminalCallableTermination::Terminates { .. }
            );
        }
        let declared_crashes = machine
            .contract
            .declared_crash_routes
            .as_deref()
            .map(terminal_semantics::static_reach::crash_flags);
        let published_crashes =
            terminal_semantics::static_reach::crash_flags(&machine.crash_routes);
        let published_ops = [
            machine.published_may_suspend,
            machine.published_may_block,
            published_crashes[0],
            published_crashes[1],
            !entry.authored_terminates,
        ];
        let mut forwarded_write_callees =
            Vec::with_capacity(direct_write_frames[index].forwarded.len());
        for site in &direct_write_frames[index].forwarded {
            let resolved = staged_owners.binary_search(&site.callee).ok();
            if let Some(callee_idx) = resolved {
                reverse_caller_edges.push((callee_idx, index));
            }
            forwarded_write_callees.push(resolved);
        }
        prepared_owners.push(PreparedOwnerPropagation {
            has_declared_service_reach,
            declared_crashes,
            published_ops,
            fixed_ops,
            base_ops,
            forwarded_reach_calls,
            forwarded_ops_calls,
            forwarded_write_callees,
        });
    }

    reverse_caller_edges.sort_unstable();
    reverse_caller_edges.dedup();
    let mut reverse_caller_offsets = vec![0usize; staged_count + 1];
    for &(callee_idx, _) in &reverse_caller_edges {
        reverse_caller_offsets[callee_idx + 1] += 1;
    }
    for owner_index in 0..staged_count {
        reverse_caller_offsets[owner_index + 1] += reverse_caller_offsets[owner_index];
    }
    let reverse_callers: Vec<usize> = reverse_caller_edges
        .into_iter()
        .map(|(_, caller_idx)| caller_idx)
        .collect();

    let update_owner = |staged: &mut [StagedApplication],
                        index: usize,
                        apply_conservative: bool|
     -> Result<bool, (MachineId, &'static str)> {
        let owner = staged[index].owner;
        let prepared = &prepared_owners[index];
        let mut next_reach = terminal_psi::ContractDependency {
            concrete: fixed_reach_services
                [fixed_reach_offsets[index]..fixed_reach_offsets[index + 1]]
                .to_vec(),
            parameters: Vec::new(),
        };
        if !prepared.has_declared_service_reach {
            for call in &staged[index].calls {
                next_reach.insert_parameter(call.binder);
            }
            for &(callee_index, call_index) in &prepared.forwarded_reach_calls {
                let callee = &staged[callee_index];
                let bindings = &staged[index].forwarded_calls[call_index].bindings;
                next_reach
                    .join_forwarded(&callee.reach, bindings, |callee_binder| {
                        let Some(ClosedReachParameter::Machine(binding)) =
                            callee.telescope.get(callee_binder as usize)
                        else {
                            return Err("forwarded reach dependency is outside callee telescope");
                        };
                        Ok(binding.selected_reach.as_slice())
                    })
                    .map_err(|reason| (owner, reason))?;
            }
        }
        let mut next_ops = prepared.base_ops.clone();
        for &(callee_idx, forwarded_pos) in &prepared.forwarded_ops_calls {
            let bindings = &staged[index].forwarded_calls[forwarded_pos].bindings;
            for (axis, next_axis) in next_ops.iter_mut().enumerate() {
                let substituted = staged[callee_idx].operational[axis]
                    .substitute(|callee_binder| {
                        if let Ok(bpos) = bindings.binary_search_by_key(&callee_binder, |(c, _)| *c)
                        {
                            let caller_binder = bindings[bpos].1;
                            let Some(ClosedReachParameter::Machine(binding)) =
                                staged[index].telescope.get(caller_binder as usize)
                            else {
                                return Err("forwarded binder is outside caller telescope");
                            };
                            Ok(terminal_psi::ContractDependency::parameter(
                                caller_binder,
                                binding_upper(binding, axis),
                            ))
                        } else {
                            let Some(ClosedReachParameter::Machine(binding)) =
                                staged[callee_idx].telescope.get(callee_binder as usize)
                            else {
                                return Err("forwarded callee binder is outside telescope");
                            };
                            Ok(binding_selected(binding, axis).into())
                        }
                    })
                    .map_err(|reason| (owner, reason))?;
                next_axis.join(&substituted);
            }
        }
        for (axis, next_axis) in next_ops.iter_mut().enumerate() {
            if (axis == 2 || axis == 3)
                && prepared
                    .declared_crashes
                    .is_some_and(|declared| !declared[axis - 2])
            {
                *next_axis = false.into();
            } else if (axis == 4 && !staged[index].authored_terminates)
                || prepared.fixed_ops[axis]
                || (axis < 4
                    && apply_conservative
                    && !next_axis.possible()
                    && prepared.published_ops[axis])
            {
                *next_axis = true.into();
            } else {
                next_axis.normalize();
            }
        }
        let mut changed = false;
        if staged[index].reach != next_reach {
            staged[index].reach = next_reach;
            changed = true;
        }
        if staged[index].operational != next_ops {
            staged[index].operational = next_ops;
            changed = true;
        }
        let mut next_write_frame = direct_write_frames[index].term.clone();
        if next_write_frame.is_some() {
            for (site, &resolved_callee) in direct_write_frames[index]
                .forwarded
                .iter()
                .zip(&prepared.forwarded_write_callees)
            {
                let Some(callee_idx) = resolved_callee else {
                    next_write_frame = None;
                    break;
                };
                let substituted = terminal_psi::substitute_write_frame_dependency(
                    &staged[callee_idx].write_frame,
                    |callee_formal| {
                        site.arg_targets
                            .get(callee_formal as usize)
                            .map_or(&[][..], Vec::as_slice)
                    },
                    |callee_binder| {
                        if let Ok(pos) = site
                            .bindings
                            .binary_search_by_key(&callee_binder, |(c, _)| *c)
                        {
                            Ok(Ok(site.bindings[pos].1))
                        } else {
                            let Some(ClosedReachParameter::Machine(binding)) =
                                staged[callee_idx].telescope.get(callee_binder as usize)
                            else {
                                return Err(
                                    "forwarded write-frame dependency is outside callee telescope",
                                );
                            };
                            Ok(Err(binding.selected_writes.as_deref()))
                        }
                    },
                    64,
                )
                .map_err(|reason| (owner, reason))?;
                terminal_psi::join_write_frame_dependency(&mut next_write_frame, &substituted);
            }
        }
        if staged[index].write_frame != next_write_frame {
            staged[index].write_frame = next_write_frame;
            changed = true;
        }
        Ok(changed)
    };

    let propagate_closed = |staged: &mut [StagedApplication],
                            apply_conservative: bool|
     -> Result<(), (MachineId, &'static str)> {
        let mut in_worklist = vec![false; staged_count];
        let mut worklist = std::collections::VecDeque::with_capacity(staged_count);
        for index in 0..staged_count {
            if update_owner(staged, index, apply_conservative)? {
                let start = reverse_caller_offsets[index];
                let end = reverse_caller_offsets[index + 1];
                for &caller_idx in &reverse_callers[start..end] {
                    if !in_worklist[caller_idx] {
                        in_worklist[caller_idx] = true;
                        worklist.push_back(caller_idx);
                    }
                }
            }
        }
        while let Some(index) = worklist.pop_front() {
            in_worklist[index] = false;
            if update_owner(staged, index, apply_conservative)? {
                let start = reverse_caller_offsets[index];
                let end = reverse_caller_offsets[index + 1];
                for &caller_idx in &reverse_callers[start..end] {
                    if !in_worklist[caller_idx] {
                        in_worklist[caller_idx] = true;
                        worklist.push_back(caller_idx);
                    }
                }
            }
        }
        Ok(())
    };
    propagate_closed(&mut staged, false)?;
    propagate_closed(&mut staged, true)?;

    for entry in staged {
        let owner = entry.owner;
        let result = (|| {
            let [
                suspension_dependency,
                blocking_dependency,
                trap_dependency,
                abort_dependency,
                termination_dependency,
            ] = entry.operational;
            let crash_dependencies = [trap_dependency, abort_dependency];
            let reach_dependency = entry.reach;
            let mut write_frame_dependency = entry.write_frame;
            let mut parameter_kinds = entry.parameter_kinds;
            let mut telescope = entry.telescope;
            let derived = reach_dependency.evaluate(|position| {
                let Some(ClosedReachParameter::Machine(binding)) = telescope.get(position as usize)
                else {
                    return Err("a static reach dependency is not a machine binder");
                };
                Ok(binding.selected_reach.as_slice())
            })?;
            let derived_writes = terminal_psi::evaluate_write_frame_dependency(
                &write_frame_dependency,
                |position| {
                    let Some(ClosedReachParameter::Machine(binding)) =
                        telescope.get(position as usize)
                    else {
                        return Err("a static write-frame dependency is not a machine binder");
                    };
                    Ok(binding.selected_writes.as_deref())
                },
            )?;
            let template_commitment = {
                let machine = closure
                    .module
                    .machine(owner)
                    .ok_or("a prepared application has no exact emitted owner")?;
                if derived_writes != machine.contract.published_writes {
                    // Polymorphic schema callbacks with differing type instantiations
                    // or opaque selected frames widen the generic dependency to ceiling.
                    if derived_writes.is_none() {
                        write_frame_dependency = None;
                    } else {
                        return Err(
                            "static callback write-frame dependency differs from the checked machine's published write frame",
                        );
                    }
                }
                let service_identity = |id| {
                    let services = &closure.module.interfaces.services;
                    let position = services
                        .binary_search_by_key(&id, |service| service.id)
                        .ok()?;
                    closure.module.identities.text(services[position].identity)
                };
                terminal_psi::closed_reach_template_commitment(
                    entry.template_base_commitment,
                    &telescope,
                    &suspension_dependency,
                    &blocking_dependency,
                    &crash_dependencies,
                    &termination_dependency,
                    &write_frame_dependency,
                    service_identity,
                    |formal, fields| {
                        terminal_semantics::borrowed_storage::portable_write_path(
                            &closure.module,
                            &machine.contract,
                            formal,
                            fields,
                        )
                    },
                )?
            };
            let machine = closure
                .module
                .machines
                .iter_mut()
                .find(|machine| machine.id == owner)
                .ok_or("a prepared application has no exact emitted owner")?;
            if derived != machine.published_service_ceiling {
                return Err(
                    "static callback reach differs from the checked machine's published reach",
                );
            }
            let specialization = machine
                .declaration
                .as_mut()
                .and_then(|declaration| declaration.specialization.as_mut())
                .ok_or("a prepared application has no checked declaration")?;
            let capture = entry.enclosing_capture.then(|| {
                let template_identity = specialization.template_callable;
                // The map supplied all the bindings. The owned method has
                // no separate static arguments at this call.
                specialization.capture = Some(CheckedMachineCapture {
                    template_identity,
                    template_commitment,
                    specialization_commitment: specialization.commitment,
                });
                ClosedReachCapture {
                    template_identity,
                    template_base_commitment: entry.template_base_commitment,
                    template_commitment,
                    suspension_dependency: suspension_dependency.clone(),
                    blocking_dependency: blocking_dependency.clone(),
                    crash_dependencies: crash_dependencies.clone(),
                    termination_dependency: termination_dependency.clone(),
                    write_frame_dependency: write_frame_dependency.clone(),
                    specialization_commitment: specialization.commitment,
                    parameter_kinds: std::mem::take(&mut parameter_kinds),
                    telescope: std::mem::take(&mut telescope),
                }
            });
            let template_identity = specialization.template_semantic_declaration;
            let specialization_commitment = specialization.commitment;
            machine.closed_reach_application = Some(ClosedReachApplication {
                template_identity,
                template_base_commitment: entry.template_base_commitment,
                template_commitment,
                suspension_dependency,
                blocking_dependency,
                crash_dependencies,
                termination_dependency,
                write_frame_dependency,
                specialization_commitment,
                parameter_kinds,
                telescope,
                capture,
                reach_dependency,
                calls: entry.calls,
                forwarded_calls: entry.forwarded_calls,
            });
            Ok(())
        })();
        result.map_err(|reason| (owner, reason))?;
    }
    Ok(())
}

pub(super) struct ReachSelection {
    callee: Option<MachineId>,
    contract: [u8; 32],
    reach: Vec<semantic_vocabulary::ServiceId>,
    writes: terminal_psi::PublishedWriteFrame,
    may_suspend: bool,
    may_block: bool,
    crashes: [bool; 2],
    terminates: bool,
    schema: Option<terminal_psi::ClosedReachSchema>,
}

impl PreparedParameter {
    fn close(
        self,
        selections: &[(terminal_psi::TerminalIdentityIndex, ReachSelection)],
    ) -> Result<ClosedReachParameter, HeaderError> {
        let (selected, bounds) = match self {
            Self::Ready(parameter) => return Ok(parameter),
            Self::Machine {
                selected, bounds, ..
            } => (selected, bounds),
        };
        let first = selections.partition_point(|(identity, _)| *identity < selected);
        let Some((_, callee)) = selections
            .get(first)
            .filter(|(identity, _)| *identity == selected)
        else {
            return Err("a selected static callback has no admitted executable declaration".into());
        };
        if selections
            .get(first + 1)
            .is_some_and(|(identity, _)| *identity == selected)
        {
            return Err(
                "a selected static callback has multiple admitted executable declarations".into(),
            );
        }
        bounds.admits(
            &callee.reach,
            callee.may_suspend,
            callee.may_block,
            callee.crashes,
            callee.terminates,
        )?;
        Ok(ClosedReachParameter::Machine(
            terminal_psi::ClosedReachMachineBinding {
                nominal_requirement: None,
                requirement_parameter_kinds: Vec::new(),
                requirement_arguments: Vec::new(),
                upper_bound: bounds.reach,
                upper_bound_may_suspend: bounds.may_suspend,
                upper_bound_may_block: bounds.may_block,
                upper_bound_crashes: bounds.crashes,
                upper_bound_terminates: bounds.terminates,
                selected_may_suspend: callee.may_suspend,
                selected_may_block: callee.may_block,
                selected_crashes: callee.crashes,
                selected_terminates: callee.terminates,
                selected_identity: selected,
                selected_contract_commitment: callee.contract,
                selected_reach: callee.reach.clone(),
                selected_writes: callee.writes.clone(),
                callee: callee.callee,
                schema: callee.schema.clone(),
            },
        ))
    }
}

/// Rigid and finite check forms share the same template owner. Commit the
/// complete ordered contract roster so no representative can hide a form.
pub(crate) fn template_commitment_for<'form>(
    template: SymbolHandle,
    forms: impl ExactSizeIterator<Item = &'form Elaboration>,
) -> Result<Option<[u8; 32]>, &'static str> {
    use terminal_psi::TargetMachineCallable;
    if forms.len() == 0 {
        return Err("a specialization's template has no check form");
    }
    let mut digest =
        DomainDigestEncoder::new(b"omega.lowered-machine-template-contract-forms.v1\0");
    digest.len(forms.len());
    for form in forms {
        let Some(TargetMachineCallable::Machine(entry)) = form.module.entry else {
            return Err("a specialization's template check form has no machine entry");
        };
        if form.machines.get(entry) != Some(&template) {
            return Err("a specialization's template check form belongs to another declaration");
        }
        // Report why the form declared no contract, when it recorded one.
        let declaration = form
            .module
            .machine(entry)
            .and_then(|machine| machine.declaration.as_ref())
            .or_else(|| {
                form.generic_callable_declarations
                    .binary_search_by_key(&entry, |row| row.machine)
                    .ok()
                    .map(|position| &form.generic_callable_declarations[position].declaration)
            })
            .ok_or_else(|| {
                form.undeclared
                    .iter()
                    .find(|(machine, _)| *machine == entry)
                    .map_or(
                        "a specialization's template check form has no exact contract",
                        |(_, reason)| *reason,
                    )
            })?;
        digest.raw(&declaration.contract);
    }
    Ok(Some(digest.finish()))
}

#[cfg(test)]
mod crash_bound_tests {
    use super::{CallbackBounds, HeaderError, PreparedParameter, ReachSelection};
    use semantic_vocabulary::MachineId;
    use terminal_psi::{ClosedReachParameter, TerminalIdentityIndex};

    /// effects.md: "`crashes none` admits only crash-free selections". The
    /// callee's published routes include inferred ones, so a private body
    /// with no `crashes` clause that can trap is refused too. Without the
    /// bound, the binder defers to whatever the selection publishes.
    fn close(
        bounds: [bool; 2],
        crashes: [bool; 2],
        bound_terminates: bool,
        selected_terminates: bool,
    ) -> Result<ClosedReachParameter, HeaderError> {
        let selected = TerminalIdentityIndex(5);
        PreparedParameter::Machine {
            selected,
            template: None,
            bounds: CallbackBounds {
                reach: None,
                may_suspend: false,
                may_block: false,
                crashes: bounds,
                terminates: bound_terminates,
            },
        }
        .close(&[(
            selected,
            ReachSelection {
                callee: Some(MachineId::new(2).unwrap()),
                contract: [1; 32],
                reach: Vec::new(),
                may_suspend: false,
                may_block: false,
                crashes,
                terminates: selected_terminates,
                writes: Some(Vec::new()),
                schema: None,
            },
        )])
    }

    #[test]
    fn a_crashes_none_binder_refuses_a_callee_with_a_crash_route() {
        assert!(matches!(
            close([false, false], [true, false], false, false),
            Err(HeaderError::CallbackBound(
                "a selected static callback exceeds its crash bound"
            ))
        ));
        assert!(matches!(
            close([true, false], [false, true], false, false),
            Err(HeaderError::CallbackBound(
                "a selected static callback exceeds its crash bound"
            ))
        ));
        assert!(matches!(
            close([true, true], [false, false], true, false),
            Err(HeaderError::CallbackBound(
                "a selected static callback omits `terminates`, and its binder promises termination"
            ))
        ));
        let Ok(ClosedReachParameter::Machine(binding)) =
            close([false, false], [false, false], false, false)
        else {
            panic!("a crash-free callee satisfies `crashes none`");
        };
        assert_eq!(binding.upper_bound_crashes, [false, false]);
        assert_eq!(binding.selected_crashes, [false, false]);
        let Ok(ClosedReachParameter::Machine(binding)) =
            close([true, true], [true, false], false, true)
        else {
            panic!("an omitted crash bound defers to the selected callee");
        };
        assert_eq!(binding.upper_bound_crashes, [true, true]);
        assert_eq!(binding.selected_crashes, [true, false]);
        assert!(!binding.upper_bound_terminates && binding.selected_terminates);
    }

    #[test]
    fn template_commitments_monotonic_tail_and_out_of_order_inserts() {
        use super::SymbolHandle;

        let mut table = super::TemplateCommitments::default();
        table.insert_key((2, 1), Ok(Some([2; 32])));
        table.insert_key((5, 1), Ok(Some([5; 32])));
        // Inline overwrite updates in place.
        table.insert_key((5, 1), Ok(Some([55; 32])));
        // Out-of-order insert & overwrite in inline fast path.
        table.insert_key((3, 0), Ok(Some([3; 32])));
        table.insert_key((3, 0), Ok(Some([33; 32])));

        assert_eq!(table.get_key((2, 1)), Some(&Ok(Some([2; 32]))));
        assert_eq!(table.get_key((3, 0)), Some(&Ok(Some([33; 32]))));
        assert_eq!(table.get_key((5, 1)), Some(&Ok(Some([55; 32]))));
        assert_eq!(table.get_key((4, 0)), None);
        assert!(table.slots.is_empty());

        // Spill past the 16-entry inline threshold and trigger open-table growth.
        for arena_index in (10u32..=90u32).rev() {
            let symbol = SymbolHandle::from_parts(arena_index, 1);
            let tag = arena_index as u8;
            table.insert(symbol, Ok(Some([tag; 32])));
        }
        assert!(!table.slots.is_empty());

        // Overwrite an existing spilled key and insert a distinct generation for the same arena index.
        let overwritten = SymbolHandle::from_parts(42, 1);
        table.insert(overwritten, Err("overwritten commitment"));
        let distinct_generation = SymbolHandle::from_parts(42, 2);
        table.insert(distinct_generation, Ok(None));

        assert_eq!(table.get_key((2, 1)), Some(&Ok(Some([2; 32]))));
        assert_eq!(table.get_key((3, 0)), Some(&Ok(Some([33; 32]))));
        assert_eq!(table.get_key((5, 1)), Some(&Ok(Some([55; 32]))));
        assert_eq!(
            table.get(&overwritten),
            Some(&Err("overwritten commitment"))
        );
        assert_eq!(table.get(&distinct_generation), Some(&Ok(None)));
        assert!(table.contains_key(&overwritten));
        assert!(table.contains_key(&distinct_generation));
        assert!(!table.contains_key(&SymbolHandle::from_parts(999, 1)));
        for arena_index in 10u32..=90u32 {
            if arena_index == 42 {
                continue;
            }
            let symbol = SymbolHandle::from_parts(arena_index, 1);
            let tag = arena_index as u8;
            assert_eq!(table.get(&symbol), Some(&Ok(Some([tag; 32]))));
        }
    }
}
