// Machine declaration publication, CFG checks, and declaration-form lowering.
//
// Directory map:
// - `declaration_forms.rs`: entry point, machine publication/CFG helpers, and pass orchestration.
// - `width_and_layout.rs`: generic integer width positivity, open layout-query, and width-generic checks.
// - `carrier_family.rs`: open carrier-family (`is_integer` / `is_fixed_width_integer`) checks.
// - `callback_templates.rs`: open static-callback template and opaque `F::ensures` checks.
// - `const_and_provider_forms.rs`: finite structural `const` generic, provider callback, and `Item::Const` checks.

use super::*;

mod callback_templates;
mod carrier_family;
mod const_and_provider_forms;
mod width_and_layout;

pub(super) struct DeclarationFormsScope<'a> {
    pub(super) input: SideTableLoweringInput<'a>,
    pub(super) target: SideTableTarget<'a>,
    pub(super) root_items: &'a [syntax_trees::item::ItemHandle],
    pub(super) primary_generic_machines: &'a [(usize, syntax_trees::item::ItemHandle)],
    pub(super) user_sources: &'a [source_text::SourceId],
    pub(super) primary_source_id: Option<source_text::SourceId>,
    pub(super) entry_id: MachineId,
}

impl<'a> DeclarationFormsScope<'a> {
    pub(super) fn is_primary_source(&self, sid: source_text::SourceId) -> bool {
        if !self.user_sources.is_empty() {
            self.user_sources.contains(&sid)
        } else {
            self.primary_source_id == Some(sid)
        }
    }

    pub(super) fn new_context(&self) -> SideTableContext<'a> {
        let mut context = SideTableContext::new(
            self.input.syntax,
            self.input.dense_index,
            self.input.resolved,
            self.input.typed,
            self.input.prepared,
        );
        for &root_h in self.root_items {
            if let Some(sym) = self
                .input
                .resolved
                .item_symbol(self.input.dense_index, root_h)
            {
                context.bind_symbol_item(sym.raw(), root_h);
            }
        }
        context
    }
}

pub(super) fn publish_layout_observation_scalar_applications(
    layout_observations: &[context::ScalarAppEntry],
    module: &mut terminal_psi::TerminalModule,
) -> bool {
    if layout_observations.is_empty() {
        return true;
    }
    let u64_scalar = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .expect("u64"),
    );
    for (index, entry_row) in layout_observations.iter().enumerate() {
        let Some(expected_id) = u64::try_from(index + 1)
            .ok()
            .and_then(semantic_vocabulary::ScalarApplicationId::new)
        else {
            return false;
        };
        let application = match *entry_row {
            context::ScalarAppEntry::LayoutObservation(subject, measurement) => {
                terminal_psi::ScalarApplication::LayoutObservation {
                    subject,
                    measurement,
                    semantics_version: terminal_psi::LayoutMeasurement::SEMANTICS_VERSION,
                    scalar_type: u64_scalar,
                }
            }
            context::ScalarAppEntry::Evaluate(machine_id)
            | context::ScalarAppEntry::UnboundExtent(machine_id) => {
                terminal_psi::ScalarApplication::Evaluate {
                    entry: terminal_psi::TargetMachineCallable::Machine(machine_id),
                    scalar_type: u64_scalar,
                }
            }
        };
        if module.scalars.scalar_applications.insert(application) != Ok(expected_id) {
            return false;
        }
    }
    true
}

pub(crate) fn publish_machine_declarations(
    declarations: &[PlannedDeclaration],
    signatures: &arena::IdTable<MachineId, crate::body::Signature>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    if declarations.is_empty() {
        return Ok(());
    }
    let mut commitment_types = None;
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    for declaration in declarations {
        let machine_id = declaration.machine;
        let machine_name = declaration.name.as_ref();
        let state_name = declaration.state.as_ref();
        let missing =
            || Unserved::Machine("planned machine has no declaration row").at_machine(machine_id);
        let signature = signatures.get(machine_id).ok_or_else(missing)?;
        let terminal_machine = module
            .machines
            .get_mut(machine_id.get() as usize - 1)
            .filter(|machine| machine.id == machine_id)
            .ok_or_else(missing)?;
        // A closed scalar body owns its complete declaration. Interning the
        // fallback rows first changes the published identity order even
        // when the body later supplies exactly the same strings.
        if let Some(source) = &declaration.scalar {
            if !terminal_machine.published_service_ceiling.is_empty()
                || !terminal_machine.published_synchronous_entries.is_empty()
            {
                return Err(
                    Unserved::Contract("scalar declaration has unplanned service reach")
                        .at_machine(machine_id),
                );
            }
            let refused = |detail| Unserved::Contract(detail).at_machine(machine_id);
            let commitment_types = match &commitment_types {
                Some(prepared) => prepared,
                None => commitment_types.insert(
                    crate::declare::commitment_types::CommitmentTypes::new(
                        &module.types.structural_types,
                    )
                    .map_err(refused)?,
                ),
            };
            terminal_machine.declaration = Some(
                crate::declare::boundary_sources::checked_declaration(
                    source,
                    signature,
                    &terminal_machine.contract,
                    commitment_types,
                    &mut identities,
                    true,
                )
                .map_err(refused)?,
            );
            continue;
        }
        let suspends = terminal_machine.published_may_suspend;
        let blocks = terminal_machine.published_may_block;
        let (machine_identity, state_identity) = match &declaration.nominal {
            Some(source) => (
                identities.intern(&source.identity(None)),
                identities.intern(&source.identity(Some(state_name))),
            ),
            None => (
                identities.intern(machine_name),
                identities.intern(&format!("{machine_name}::{state_name}")),
            ),
        };
        // The proof roster names a concrete callable. Distinct methods,
        // states and specializations can all share the written name.
        let (semantic_identity, callable_identity) = declaration.identities(&mut identities);
        let (parameter_types, result_identity) = published_machine_types(
            terminal_machine,
            &module.types.structural_types,
            &module.execution.callables,
            &mut identities,
        )
        .ok_or_else(|| {
            Unserved::Contract("machine signature has no published type identity")
                .at_machine(machine_id)
        })?;
        let contract = side_table_machine_contract_commitment(
            machine_id,
            machine_name,
            state_name,
            terminal_machine.parameter_order.len(),
            suspends,
            blocks,
        );
        terminal_machine.declaration = Some(terminal_psi::CheckedMachineDeclaration {
            crypto_round: declaration
                .nominal
                .as_ref()
                .and_then(|source| source.crypto_round),
            machine: terminal_psi::NominalDeclarationIdentity::new(machine_identity),
            state: terminal_psi::NominalDeclarationIdentity::new(state_identity),
            semantic_declaration: semantic_identity,
            parameter_types,
            callable: callable_identity,
            result_type: result_identity,
            contract,
            published_may_suspend: suspends,
            published_may_block: blocks,
            specialization: None,
        });
    }
    module.identities = identities.build();
    Ok(())
}

pub(in crate::side_table_lowering) fn scalar_identity(
    value_type: crate::body::ValueType,
) -> Option<std::sync::Arc<str>> {
    let crate::body::ValueType::Scalar(scalar, _) = value_type else {
        return None;
    };
    terminal_semantics::calls::owned_activation::scalar_identity(scalar).map(std::sync::Arc::from)
}

/// A runtime signature interleaves scalar values with places. A borrowed
/// scalar is a place too. Its type is the storage row, while its access and
/// region remain on the parameter. Erased source formals have no wire slot.
pub(in crate::side_table_lowering) fn published_machine_types(
    machine: &terminal_psi::TerminalMachine,
    types: &[terminal_psi::StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Option<(
    Vec<terminal_psi::TerminalIdentityIndex>,
    terminal_psi::TerminalIdentityIndex,
)> {
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{BoundaryParameterKind, TerminalMachineResult};
    use terminal_semantics::calls::owned_activation::scalar_identity;

    let storage = |id| terminal_psi::find_structural_type(types, id).map(|row| row.identity);
    let scalar = |ty, identities: &mut terminal_psi::TerminalIdentityTableBuilder| match ty {
        ScalarType::Callable(id) => Some(callables.contract(id)?.identity),
        _ => Some(identities.intern(&scalar_identity(ty)?)),
    };
    let result = match machine.result {
        TerminalMachineResult::Scalar(value) => scalar(value.scalar_type, identities)?,
        TerminalMachineResult::Structural(ref value) => storage(value.structural_type)?,
        TerminalMachineResult::Unit => identities.intern("unit"),
    };
    let mut values = machine.parameters.iter();
    let mut places = machine.structural_parameters.iter();
    let mut parameters = Vec::with_capacity(machine.parameter_order.len());
    for kind in &machine.parameter_order {
        parameters.push(match kind {
            BoundaryParameterKind::Scalar => scalar(values.next()?.scalar_type, identities)?,
            BoundaryParameterKind::Structural => storage(places.next()?.structural_type)?,
        });
    }
    if values.next().is_some() || places.next().is_some() {
        return None;
    }
    Some((parameters, result))
}

/// Computes a deterministic non-zero 32-byte contract commitment for a side-table-lowered
/// machine so Stage 07 `publish_checked_program` accepts its `CheckedMachineDeclaration`.
pub(in crate::side_table_lowering) fn side_table_machine_contract_commitment(
    machine_id: MachineId,
    machine_name: &str,
    state_name: &str,
    parameter_count: usize,
    suspends: bool,
    blocks: bool,
) -> [u8; 32] {
    // Mix the 64-bit FNV-1a state across four 8-byte chunks to derive a deterministic 32-byte digest.
    let mut commitment = [0u8; 32];
    let mut state: u64 = 0xcbf2_9ce4_8422_2325 ^ machine_id.get();
    let mix = |acc: &mut u64, byte: u8| {
        *acc ^= u64::from(byte);
        *acc = acc.wrapping_mul(0x0000_0100_0000_01b3);
    };
    for &byte in machine_name.as_bytes() {
        mix(&mut state, byte);
    }
    mix(&mut state, b':');
    for &byte in state_name.as_bytes() {
        mix(&mut state, byte);
    }
    for byte in (parameter_count as u64).to_le_bytes() {
        mix(&mut state, byte);
    }
    mix(&mut state, u8::from(suspends) | (u8::from(blocks) << 1));
    for chunk in 0..4 {
        mix(&mut state, chunk as u8);
        let bytes = state.to_le_bytes();
        commitment[chunk * 8..(chunk + 1) * 8].copy_from_slice(&bytes);
    }
    commitment
}

pub(in crate::side_table_lowering) fn terminator_targets(
    terminator: &terminal_psi::Terminator,
) -> Vec<semantic_vocabulary::BlockId> {
    match terminator {
        terminal_psi::Terminator::Jump { target, .. } => vec![*target],
        terminal_psi::Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => vec![when_true.target, when_false.target],
        terminal_psi::Terminator::StructuralCase { cases, .. } => {
            cases.iter().map(|case| case.target).collect()
        }
        _ => Vec::new(),
    }
}

pub(in crate::side_table_lowering) fn machine_cfg_is_acyclic(
    machine: &terminal_psi::TerminalMachine,
) -> bool {
    let block_count = machine.blocks.len();
    let mut state = vec![0u8; block_count]; // 0 = unvisited, 1 = visiting, 2 = done
    fn dfs(machine: &terminal_psi::TerminalMachine, block_index: usize, state: &mut [u8]) -> bool {
        state[block_index] = 1;
        for target_id in terminator_targets(&machine.blocks[block_index].terminator) {
            if let Some(target_index) = machine
                .blocks
                .iter()
                .position(|block| block.id == target_id)
            {
                if state[target_index] == 1 {
                    return false;
                }
                if state[target_index] == 0 && !dfs(machine, target_index, state) {
                    return false;
                }
            }
        }
        state[block_index] = 2;
        true
    }
    for index in 0..block_count {
        if state[index] == 0 && !dfs(machine, index, &mut state) {
            return false;
        }
    }
    true
}

pub(in crate::side_table_lowering) fn machine_has_only_direct_calls(
    machine: &terminal_psi::TerminalMachine,
) -> bool {
    !machine.blocks.iter().any(|block| {
        matches!(
            block.terminator,
            terminal_psi::Terminator::ExternalCompletion { .. }
        ) || block.operations.iter().any(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::BoundaryCall { .. }
                    | terminal_psi::OperationKind::CallMachine { .. }
            )
        })
    })
}

pub(in crate::side_table_lowering) fn machine_direct_callees(
    machine: &terminal_psi::TerminalMachine,
) -> impl Iterator<Item = MachineId> + '_ {
    machine.blocks.iter().flat_map(|block| {
        let op_callees = block
            .operations
            .iter()
            .filter_map(|operation| match operation.kind {
                terminal_psi::OperationKind::Call { callee, .. }
                | terminal_psi::OperationKind::CallUnit { callee, .. }
                | terminal_psi::OperationKind::CallStructuralScalar { callee, .. }
                | terminal_psi::OperationKind::CallStructural { callee, .. }
                | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                    callee, ..
                } => Some(callee),
                _ => None,
            });
        let terminator_callee = match block.terminator {
            terminal_psi::Terminator::InvokeNoNormal { callee, .. } => Some(callee),
            _ => None,
        };
        op_callees.chain(terminator_callee)
    })
}

/// Lowers auxiliary Stage 06 checking forms (`GenericForms`) for primary-file
/// declarations that are not covered by concrete monomorphized runtime machines:
/// 1. `Item::Const` initializers whose record type (or nested field/element type)
///    carries standing `data requires` clauses.
/// 2. Generic `Item::Machine` templates with `const` integer parameters used as
///    parameterized integer widths (`u<N>` / `i<N>`), emitting canonical
///    `ObligationKind::IntegerWidthPositive` obligations via `lower_side_table_program`.
pub fn lower_side_table_declaration_forms(
    input: SideTableLoweringInput<'_>,
    target: SideTableTarget<'_>,
) -> Checked<Vec<terminal_check_tables::compilation::GenericForms>> {
    lower_side_table_declaration_forms_for_sources(input, target, &[])
}

pub(super) fn attach_single_form_declaration_and_envelope(
    elaboration: &mut Elaboration,
    entry_id: MachineId,
    machine_name: &str,
    state_name: &str,
) {
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let machine_identity = identities.intern(machine_name);
    let state_identity = identities.intern(state_name);
    let semantic_identity = identities.intern(&format!("{machine_name}::{state_name}"));
    let callable_identity = identities.intern(&format!("callable::{machine_name}"));
    let result_identity = identities.intern("unit");
    if let Some(terminal_machine) = elaboration
        .module
        .machines
        .iter_mut()
        .find(|machine| machine.id == entry_id)
    {
        let parameter_types = (0..terminal_machine.parameter_order.len())
            .map(|index| identities.intern(&format!("param_{index}")))
            .collect();
        let contract = side_table_machine_contract_commitment(
            entry_id,
            machine_name,
            state_name,
            terminal_machine.parameter_order.len(),
            false,
            false,
        );
        terminal_machine.declaration = Some(terminal_psi::CheckedMachineDeclaration {
            crypto_round: None,
            machine: terminal_psi::NominalDeclarationIdentity::new(machine_identity),
            state: terminal_psi::NominalDeclarationIdentity::new(state_identity),
            semantic_declaration: semantic_identity,
            parameter_types,
            callable: callable_identity,
            result_type: result_identity,
            contract,
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        });
    }
    elaboration.module.identities = identities.build();
    elaboration.module.execution.callables.machine_envelopes =
        vec![Some(terminal_psi::TerminalMachineEnvelope {
            machine: entry_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        })];
}

pub fn lower_side_table_declaration_forms_for_sources(
    input: SideTableLoweringInput<'_>,
    target: SideTableTarget<'_>,
    user_sources: &[source_text::SourceId],
) -> Checked<Vec<terminal_check_tables::compilation::GenericForms>> {
    use syntax_trees::item::{Item, TypeParameterKind};

    if !input.resolved.is_ok() || !input.typed.is_ok() || !input.prepared.is_ok() {
        return Ok(Vec::new());
    }

    let root_items: &[syntax_trees::item::ItemHandle] = &input.syntax.roots.items;
    let primary_source_id = input
        .entry_specialization
        .and_then(|spec| input.prepared.specs.get(spec.zero_based_index()))
        .and_then(|entry| {
            root_items.iter().find_map(|&handle| {
                let sym = input.resolved.item_symbol(input.dense_index, handle)?;
                if sym.raw() != entry.declaration_symbol_id {
                    return None;
                }
                match input.syntax.items.item(handle) {
                    Item::Machine(machine) => Some(machine.name.source_span().source_id),
                    _ => None,
                }
            })
        })
        .or_else(|| {
            let syntax_source_id = input.syntax.source_id;
            let owns = root_items
                .iter()
                .any(|&handle| match input.syntax.items.item(handle) {
                    Item::Machine(m) => m.name.source_span().source_id == syntax_source_id,
                    Item::Data(d) => d.name.source_span().source_id == syntax_source_id,
                    Item::Const(c) => c.name.source_span().source_id == syntax_source_id,
                    _ => false,
                });
            if owns {
                Some(syntax_source_id)
            } else {
                root_items
                    .iter()
                    .find_map(|&handle| match input.syntax.items.item(handle) {
                        Item::Machine(m) => Some(m.name.source_span().source_id),
                        Item::Data(d) => Some(d.name.source_span().source_id),
                        Item::Const(c) => Some(c.name.source_span().source_id),
                        _ => None,
                    })
            }
        });

    let primary_sid = primary_source_id;
    let is_primary_source = |sid: source_text::SourceId| -> bool {
        if !user_sources.is_empty() {
            user_sources.contains(&sid)
        } else {
            primary_sid == Some(sid)
        }
    };
    if user_sources.is_empty() && primary_sid.is_none() {
        return Ok(Vec::new());
    }

    // Fast-path scan: check whether primary file has any standing-requires data + const,
    // or any generic machine with const type parameters.
    let mut has_primary_const = false;
    let mut has_data_with_requires = false;
    let mut has_primary_conformance = false;
    let mut primary_generic_machines: Vec<(usize, syntax_trees::item::ItemHandle)> = Vec::new();

    for (idx, &handle) in root_items.iter().enumerate() {
        match input.syntax.items.item(handle) {
            Item::Const(const_def) => {
                if is_primary_source(const_def.name.source_span().source_id) {
                    has_primary_const = true;
                }
            }
            Item::Data(data_def) => {
                if !data_def.requires_facts.is_empty() {
                    has_data_with_requires = true;
                }
            }
            Item::Conformance(conformance) => {
                let conf_source = conformance
                    .alias
                    .as_ref()
                    .unwrap_or(&conformance.trait_name)
                    .source_span()
                    .source_id;
                if is_primary_source(conf_source) {
                    has_primary_conformance = true;
                }
            }
            Item::Machine(machine_def)
                if is_primary_source(machine_def.name.source_span().source_id)
                    && !machine_def.type_parameters.is_empty()
                    && input
                        .syntax
                        .items
                        .type_parameters(machine_def.type_parameters)
                        .iter()
                        .any(|tp| {
                            matches!(
                                tp.kind,
                                TypeParameterKind::Const { .. } | TypeParameterKind::Type
                            )
                        }) =>
            {
                primary_generic_machines.push((idx, handle));
            }
            Item::Capability(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => {}
        }
    }

    if !(has_primary_const && has_data_with_requires)
        && primary_generic_machines.is_empty()
        && !has_primary_conformance
    {
        return Ok(Vec::new());
    }

    let scope = DeclarationFormsScope {
        input,
        target,
        root_items,
        primary_generic_machines: &primary_generic_machines,
        user_sources,
        primary_source_id: primary_sid,
        entry_id: MachineId::new(1).expect("entry machine id"),
    };

    let mut forms = Vec::new();
    width_and_layout::lower_width_and_layout_forms(&scope, &mut forms)?;
    carrier_family::lower_open_carrier_family_forms(&scope, &mut forms)?;
    callback_templates::lower_open_callback_template_forms(&scope, &mut forms);
    const_and_provider_forms::lower_open_enum_const_and_provider_forms(&scope, &mut forms);
    const_and_provider_forms::lower_const_standing_requires_forms(
        &scope,
        has_primary_const,
        has_data_with_requires,
        &mut forms,
    )?;

    Ok(forms)
}
