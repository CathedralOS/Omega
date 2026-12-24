// Machine declaration publication, CFG checks, and declaration-form lowering.

use super::*;

pub(crate) fn publish_machine_declarations(
    declarations: &[PlannedDeclaration<'_>],
    signatures: &arena::IdTable<MachineId, crate::body::Signature>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    if declarations.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    for declaration in declarations {
        let machine_id = declaration.machine;
        let machine_name = declaration.name;
        let state_name = declaration.state;
        let missing = || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Machine("planned machine has no declaration row"),
            )
        };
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
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Contract("scalar declaration has unplanned service reach"),
                ));
            }
            terminal_machine.declaration = Some(
                crate::declare::boundary_sources::checked_declaration(
                    source,
                    signature,
                    &terminal_machine.contract,
                    &module.types.structural_types,
                    &mut identities,
                    true,
                )
                .map_err(|detail| {
                    refuse(machine_id, Construct::Machine, Unserved::Contract(detail))
                })?,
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
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Contract("machine signature has no published type identity"),
            )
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
    ty: crate::body::ValueType,
) -> Option<String> {
    let crate::body::ValueType::Scalar(scalar, _) = ty else {
        return None;
    };
    terminal_semantics::calls::owned_activation::scalar_identity(scalar)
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

pub fn lower_side_table_declaration_forms_for_sources(
    input: SideTableLoweringInput<'_>,
    target: SideTableTarget<'_>,
    user_sources: &[source_text::SourceId],
) -> Checked<Vec<terminal_check_tables::compilation::GenericForms>> {
    use crate::SourceOrigin;
    use crate::body::{
        ArmGuard, Body, RecordType, Signature, Statement, StorageShape, Target, ValueType,
    };
    use arena::IdTable;
    use semantic_vocabulary::{IntegerSign, ScalarType, StructuralTypeId, ValueId, WidthParameter};
    use syntax_trees::item::{CapabilityContractKind, Item, ProofFact, TypeParameterKind};
    use syntax_trees::types::TypeReferenceNode;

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
            _ => {}
        }
    }

    if !(has_primary_const && has_data_with_requires)
        && primary_generic_machines.is_empty()
        && !has_primary_conformance
    {
        return Ok(Vec::new());
    }

    fn attach_single_form_declaration_and_envelope(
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

    let mut forms = Vec::new();
    let entry_id = MachineId::new(1).expect("entry machine id");

    // 1. Generic integer width positivity checks (`ObligationKind::IntegerWidthPositive`).
    use symbol_resolved_trees::side_table::{IntrinsicDeclaration, SymbolId};
    fn collect_width_parameters(
        context: &SideTableContext<'_>,
        handle: syntax_trees::types::TypeReferenceHandle,
        const_params: &[(SymbolId, String)],
        used: &mut Vec<usize>,
    ) {
        if !handle.is_valid() {
            return;
        }
        let syntax = context.syntax;
        match syntax.type_references.type_reference(handle) {
            TypeReferenceNode::Generic { arguments, .. } => {
                let arg_handles = syntax.type_references.type_reference_handles(*arguments);
                let constructor = context
                    .resolved
                    .type_symbol(context.dense_index, handle)
                    .and_then(|symbol| context.resolved.intrinsic(symbol.raw()));
                if let (
                    Some(IntrinsicDeclaration::Signed | IntrinsicDeclaration::Unsigned),
                    [width],
                ) = (constructor, arg_handles)
                {
                    let selected = match syntax.type_references.type_reference(*width) {
                        TypeReferenceNode::Named(_) => {
                            context.resolved.type_symbol(context.dense_index, *width)
                        }
                        TypeReferenceNode::ConstExpression(expression) => context
                            .resolved
                            .expression_symbol(context.dense_index, *expression),
                        _ => None,
                    };
                    if let Some(symbol) = selected
                        && let Some(index) = const_params
                            .iter()
                            .position(|(binder, _)| *binder == symbol)
                        && !used.contains(&index)
                    {
                        used.push(index);
                    }
                }
                for &arg in arg_handles {
                    collect_width_parameters(context, arg, const_params, used);
                }
            }
            TypeReferenceNode::Reference { referee, .. } => {
                collect_width_parameters(context, *referee, const_params, used);
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                collect_width_parameters(context, *base_type, const_params, used);
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                collect_width_parameters(context, *element_type, const_params, used);
            }
            TypeReferenceNode::Callable { signature } => {
                let sig = syntax.items.state_signature(*signature);
                for &param_handle in syntax.items.state_parameters(sig.parameters) {
                    let param = syntax.items.state_parameter(param_handle);
                    collect_width_parameters(context, param.type_reference, const_params, used);
                }
                collect_width_parameters(context, sig.return_type, const_params, used);
            }
            _ => {}
        }
    }

    if !primary_generic_machines.is_empty() {
        let context = SideTableContext::new(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
        );
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let const_params: Vec<(SymbolId, String)> = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters)
                .iter()
                .filter_map(|tp| match tp.kind {
                    TypeParameterKind::Const { .. } => Some((
                        input.resolved.parameter_symbol(tp.name.source_span())?,
                        tp.name.as_str(input.syntax).to_owned(),
                    )),
                    _ => None,
                })
                .collect();
            fn record_width_param_symbol(
                symbol: Option<SymbolId>,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                if let Some(symbol) = symbol
                    && let Some(index) = const_params
                        .iter()
                        .position(|(binder, _)| *binder == symbol)
                    && !used.contains(&index)
                {
                    used.push(index);
                }
            }

            fn collect_width_parameters_in_static_arg(
                context: &SideTableContext<'_>,
                arg: &syntax_trees::expression::StaticMachineArgument,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                if arg.type_reference.is_valid() {
                    collect_width_parameters(context, arg.type_reference, const_params, used);
                }
                if let Some(app) = &arg.application {
                    let is_width_ctor = context
                        .resolved
                        .static_argument_symbol(context.dense_index, arg)
                        .and_then(|symbol| context.resolved.intrinsic(symbol.raw()))
                        .is_some_and(|kind| {
                            matches!(
                                kind,
                                IntrinsicDeclaration::Signed | IntrinsicDeclaration::Unsigned
                            )
                        });
                    if is_width_ctor && let [width] = &app.arguments[..] {
                        if width.type_reference.is_valid() {
                            let selected = match context
                                .syntax
                                .type_references
                                .type_reference(width.type_reference)
                            {
                                TypeReferenceNode::Named(_) => context
                                    .resolved
                                    .type_symbol(context.dense_index, width.type_reference),
                                TypeReferenceNode::ConstExpression(expression) => context
                                    .resolved
                                    .expression_symbol(context.dense_index, *expression),
                                _ => None,
                            };
                            record_width_param_symbol(selected, const_params, used);
                        } else {
                            let selected = context
                                .resolved
                                .static_argument_symbol(context.dense_index, width);
                            if selected.is_some() {
                                record_width_param_symbol(selected, const_params, used);
                            } else if width.path.len() == 1 {
                                let name = width.path[0].as_str(context.syntax);
                                if let Some(index) = const_params
                                    .iter()
                                    .position(|(_, param_name)| param_name == name)
                                    && !used.contains(&index)
                                {
                                    used.push(index);
                                }
                            }
                        }
                    }
                    for sub_arg in &app.arguments {
                        collect_width_parameters_in_static_arg(
                            context,
                            sub_arg,
                            const_params,
                            used,
                        );
                    }
                }
            }

            fn collect_width_parameters_in_expr(
                context: &SideTableContext<'_>,
                handle: syntax_trees::expression::ExpressionHandle,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                use syntax_trees::expression::ExpressionNode;
                if !handle.is_valid() {
                    return;
                }
                let syntax = context.syntax;
                match syntax.expressions.expression(handle) {
                    ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } => {
                        for arg in &app.arguments {
                            collect_width_parameters_in_static_arg(
                                context,
                                arg,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::Call(call) => {
                        collect_width_parameters_in_expr(context, call.callee, const_params, used);
                        collect_width_parameters_in_expr(
                            context,
                            call.receiver,
                            const_params,
                            used,
                        );
                        for &arg in syntax.expressions.expression_handles(call.arguments) {
                            collect_width_parameters_in_expr(context, arg, const_params, used);
                        }
                        for arg in &call.machine_arguments {
                            collect_width_parameters_in_static_arg(
                                context,
                                arg,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::Binary(binary) => {
                        collect_width_parameters_in_expr(context, binary.left, const_params, used);
                        collect_width_parameters_in_expr(context, binary.right, const_params, used);
                    }
                    ExpressionNode::Unary(unary) => {
                        collect_width_parameters_in_expr(
                            context,
                            unary.operand,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Cast(cast_handle) => {
                        let cast = syntax.expressions.cast(*cast_handle);
                        collect_width_parameters_in_expr(context, cast.value, const_params, used);
                        collect_width_parameters(context, cast.target_type, const_params, used);
                    }
                    ExpressionNode::Indexed(indexed) => {
                        collect_width_parameters_in_expr(
                            context,
                            indexed.collection,
                            const_params,
                            used,
                        );
                        collect_width_parameters_in_expr(
                            context,
                            indexed.index,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Member(member_handle) => {
                        let member = syntax.expressions.member(*member_handle);
                        collect_width_parameters_in_expr(
                            context,
                            member.receiver,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Borrow(borrow) => {
                        collect_width_parameters_in_expr(
                            context,
                            borrow.target,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::TypeExpression(type_ref)
                    | ExpressionNode::ZeroValue(type_ref) => {
                        collect_width_parameters(context, *type_ref, const_params, used);
                    }
                    ExpressionNode::Block(block) => {
                        for &stmt in syntax.statements.block_statements(block.statements) {
                            collect_width_parameters_in_stmt(context, stmt, const_params, used);
                        }
                        collect_width_parameters_in_expr(context, block.tail, const_params, used);
                    }
                    ExpressionNode::Match(match_expr) => {
                        for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                            let capture = syntax.expressions.match_subject(capture_handle);
                            collect_width_parameters_in_expr(
                                context,
                                capture.subject,
                                const_params,
                                used,
                            );
                        }
                        for arm in syntax.expressions.match_arms(match_expr.arms) {
                            collect_width_parameters_in_expr(
                                context,
                                arm.guard,
                                const_params,
                                used,
                            );
                            collect_width_parameters_in_expr(
                                context,
                                arm.value,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::StructLiteral(lit_handle) => {
                        let lit = syntax.expressions.struct_literal(*lit_handle);
                        for field in syntax.expressions.struct_fields(lit.fields) {
                            collect_width_parameters_in_expr(
                                context,
                                field.value,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::ArrayLiteral(elements) => {
                        for &element in syntax.expressions.expression_handles(*elements) {
                            collect_width_parameters_in_expr(context, element, const_params, used);
                        }
                    }
                    ExpressionNode::Membership(membership_handle) => {
                        let membership = syntax.expressions.membership(*membership_handle);
                        collect_width_parameters_in_expr(
                            context,
                            membership.value,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Range(range) => {
                        collect_width_parameters_in_expr(context, range.start, const_params, used);
                        collect_width_parameters_in_expr(context, range.end, const_params, used);
                    }
                    _ => {}
                }
            }

            fn collect_width_parameters_in_stmt(
                context: &SideTableContext<'_>,
                stmt_handle: syntax_trees::statement::StatementHandle,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                use syntax_trees::statement::{StatementNode, TransitionGuardNode};
                let syntax = context.syntax;
                match syntax.statements.statement(stmt_handle) {
                    StatementNode::LocalData(local_handle) => {
                        let local = syntax.statements.local_data(*local_handle);
                        collect_width_parameters(context, local.type_reference, const_params, used);
                        collect_width_parameters_in_expr(
                            context,
                            local.initial_value,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::Assignment(assignment) => {
                        collect_width_parameters_in_expr(
                            context,
                            assignment.target,
                            const_params,
                            used,
                        );
                        collect_width_parameters_in_expr(
                            context,
                            assignment.value,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::Call(call) => {
                        collect_width_parameters_in_expr(
                            context,
                            call.expression,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::ProofOutputBindingStatement(proof_stmt) => {
                        collect_width_parameters_in_expr(
                            context,
                            proof_stmt.call,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::Expression(expr) => {
                        collect_width_parameters_in_expr(context, *expr, const_params, used);
                    }
                    StatementNode::Transition(transition_handle) => {
                        let transition = syntax.statements.transition(*transition_handle);
                        if let TransitionGuardNode::When(expr) = transition.guard {
                            collect_width_parameters_in_expr(context, expr, const_params, used);
                        }
                        if let Some(expr) = syntax
                            .statements
                            .transition_target(transition.target)
                            .expression()
                        {
                            collect_width_parameters_in_expr(context, expr, const_params, used);
                        }
                    }
                    StatementNode::Dispatch(dispatch_handle) => {
                        let dispatch = syntax.statements.dispatch(*dispatch_handle);
                        for &subject in syntax.statements.expression_handles(dispatch.subjects) {
                            collect_width_parameters_in_expr(context, subject, const_params, used);
                        }
                        for arm in &dispatch.arms {
                            if let TransitionGuardNode::When(expr) = arm.guard {
                                collect_width_parameters_in_expr(context, expr, const_params, used);
                            }
                            if let Some(expr) =
                                syntax.statements.transition_target(arm.target).expression()
                            {
                                collect_width_parameters_in_expr(context, expr, const_params, used);
                            }
                        }
                    }
                    _ => {}
                }
            }

            fn collect_width_parameters_in_contracts(
                context: &SideTableContext<'_>,
                contracts: arena::HandleSpan<syntax_trees::declarations::CapabilityContract>,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                for contract in context.syntax.items.capability_contracts(contracts) {
                    for fact in context.syntax.items.proof_facts(contract.facts) {
                        match fact {
                            ProofFact::Expression(expr) => {
                                collect_width_parameters_in_expr(
                                    context,
                                    *expr,
                                    const_params,
                                    used,
                                );
                            }
                            ProofFact::Membership(membership) => {
                                collect_width_parameters_in_expr(
                                    context,
                                    membership.value,
                                    const_params,
                                    used,
                                );
                                for &arg in context
                                    .syntax
                                    .type_references
                                    .type_reference_handles(membership.domain_arguments)
                                {
                                    collect_width_parameters(context, arg, const_params, used);
                                }
                            }
                        }
                    }
                }
            }

            let mut used_width_params = Vec::new();
            collect_width_parameters_in_contracts(
                &context,
                machine_def.contracts,
                &const_params,
                &mut used_width_params,
            );
            for &state_handle in input.syntax.items.state_handles(machine_def.states) {
                let state = input.syntax.items.state(state_handle);
                collect_width_parameters_in_contracts(
                    &context,
                    state.contracts,
                    &const_params,
                    &mut used_width_params,
                );
                for &param_handle in input.syntax.items.state_parameters(state.parameters) {
                    let param = input.syntax.items.state_parameter(param_handle);
                    collect_width_parameters(
                        &context,
                        param.type_reference,
                        &const_params,
                        &mut used_width_params,
                    );
                }
                collect_width_parameters(
                    &context,
                    state.return_type,
                    &const_params,
                    &mut used_width_params,
                );
                for &stmt_handle in input.syntax.items.statements(state.statements) {
                    collect_width_parameters_in_stmt(
                        &context,
                        stmt_handle,
                        &const_params,
                        &mut used_width_params,
                    );
                }
            }
            if used_width_params.is_empty() {
                continue;
            }

            let width_count = used_width_params.len();
            let mut parameters = Vec::with_capacity(width_count * 2);
            // Static value parameters form a suffix of the parameter list (`width_count..2*width_count`).
            // Output is Unit (no scalar MachineResult), so MachineParameter { position: width_count + i }
            // receives ValueId(1 + width_count + i).
            for param_index in 0..width_count {
                let width_value = ValueId::new((width_count + param_index + 1) as u64)
                    .expect("nonzero width ValueId");
                let carrier = IntegerType::parameterized(
                    IntegerSign::Unsigned,
                    WidthParameter {
                        owner: entry_id,
                        value: width_value,
                    },
                );
                parameters.push(ValueType::plain(ScalarType::Integer(carrier)));
            }
            for _ in 0..width_count {
                parameters.push(ValueType::plain(ScalarType::Integer(u64_type)));
            }

            let mut signature = Signature::unread();
            signature.parameters = parameters.clone();
            signature.result = None;
            let mut requires_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            if let Some(&entry_state_handle) =
                input.syntax.items.state_handles(machine_def.states).first()
            {
                let entry_state = input.syntax.items.state(entry_state_handle);
                for contract in input
                    .syntax
                    .items
                    .capability_contracts(entry_state.contracts)
                {
                    if matches!(contract.kind, CapabilityContractKind::Requires) {
                        requires_facts
                            .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                    }
                }
            }
            let mut all_formal_names = vec![String::new(); width_count];
            all_formal_names.extend(
                used_width_params
                    .iter()
                    .map(|&index| const_params[index].1.clone()),
            );
            signature.requires = contracts::lower_generic_width_requires(
                &context,
                entry_id,
                &all_formal_names,
                &signature,
                &requires_facts,
            );

            let mut signatures = IdTable::default();
            signatures.push(signature);
            let mut bodies = IdTable::default();
            bodies.push(Body {
                assembly_target_requirement: Default::default(),
                slots: parameters,
                statements: vec![Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Unit,
                    source: SourceOrigin::Authored(machine_def.name.source_span()),
                }],
                has_selected_call: false,
            });
            let empty_records = IdTable::default();
            let empty_callables = crate::callables::CallableNamespace::default();
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let mut elaboration = crate::elaboration::lower_side_table_program(
                Some(entry_id),
                &mut [],
                &[],
                &bodies,
                &signatures,
                &[],
                &empty_records,
                &empty_callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &[],
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            )?;
            crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration)?;
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            elaboration.value_parameters =
                IdTable::from_rows([(entry_id, width_count)]).expect("dense single entry");
            let machine_names = terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: all_formal_names,
                ..Default::default()
            };
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(machine_names);
            elaboration.names = names;
            for (machine_id, calls) in &context.clause_calls {
                if let Some(machine) = elaboration
                    .module
                    .machines
                    .iter()
                    .find(|machine| machine.id == *machine_id)
                {
                    elaboration.clause_applications.push(
                        terminal_check_tables::program::ClauseApplications {
                            diagnostic: *machine_id,
                            inputs: machine.parameters.clone(),
                            places: machine.structural_parameters.clone(),
                            result: machine.result.clone(),
                            calls: calls.clone(),
                        },
                    );
                }
            }
            elaboration.callback_bound_violations = context.callback_bound_violations.clone();
            elaboration.boundary_display_names = context.boundary_display_names.clone();
            elaboration
                .boundary_display_names
                .sort_unstable_by_key(|(id, _)| *id);

            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1b. Open-generic layout-query arithmetic/cast checks over rigid type parameters.
    if !primary_generic_machines.is_empty() {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        use symbol_resolved_trees::side_table::CallRouteKind;
        use terminal_psi::LayoutMeasurement;

        fn collect_type_param_layout_queries_in_expr(
            context: &SideTableContext<'_>,
            handle: syntax_trees::expression::ExpressionHandle,
            type_params: &[SymbolId],
            out: &mut Vec<(SymbolId, LayoutMeasurement)>,
        ) {
            use syntax_trees::expression::ExpressionNode;
            if !handle.is_valid() {
                return;
            }
            let syntax = context.syntax;
            match syntax.expressions.expression(handle) {
                ExpressionNode::Call(call) => {
                    if let Some(CallRouteKind::DataLayout(query)) = context
                        .resolved
                        .call_route_for_expression(context.dense_index, handle)
                        .map(|route| route.kind)
                    {
                        let measurement = match query {
                            DataLayoutQueryKind::Size => LayoutMeasurement::Size,
                            DataLayoutQueryKind::Alignment => LayoutMeasurement::Alignment,
                        };
                        let args = if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(app),
                                ..
                            } = syntax.expressions.expression(call.callee)
                        {
                            &app.arguments[..]
                        } else {
                            &call.machine_arguments[..]
                        };
                        if let [operand] = args
                            && operand.application.is_none()
                        {
                            let sym = if operand.type_reference.is_valid() {
                                context
                                    .resolved
                                    .type_symbol(context.dense_index, operand.type_reference)
                            } else {
                                context
                                    .resolved
                                    .static_argument_symbol(context.dense_index, operand)
                            };
                            if let Some(sym) = sym
                                && type_params.contains(&sym)
                                && !out.contains(&(sym, measurement))
                            {
                                out.push((sym, measurement));
                            }
                        }
                    }
                    collect_type_param_layout_queries_in_expr(
                        context,
                        call.callee,
                        type_params,
                        out,
                    );
                    collect_type_param_layout_queries_in_expr(
                        context,
                        call.receiver,
                        type_params,
                        out,
                    );
                    for &arg in syntax.expressions.expression_handles(call.arguments) {
                        collect_type_param_layout_queries_in_expr(context, arg, type_params, out);
                    }
                }
                ExpressionNode::Binary(binary) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        binary.left,
                        type_params,
                        out,
                    );
                    collect_type_param_layout_queries_in_expr(
                        context,
                        binary.right,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Unary(unary) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        unary.operand,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Cast(cast_handle) => {
                    let cast = syntax.expressions.cast(*cast_handle);
                    collect_type_param_layout_queries_in_expr(
                        context,
                        cast.value,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Block(block) => {
                    for &stmt in syntax.statements.block_statements(block.statements) {
                        collect_type_param_layout_queries_in_stmt(context, stmt, type_params, out);
                    }
                    collect_type_param_layout_queries_in_expr(
                        context,
                        block.tail,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Match(match_expr) => {
                    for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                        let capture = syntax.expressions.match_subject(capture_handle);
                        collect_type_param_layout_queries_in_expr(
                            context,
                            capture.subject,
                            type_params,
                            out,
                        );
                    }
                    for arm in syntax.expressions.match_arms(match_expr.arms) {
                        collect_type_param_layout_queries_in_expr(
                            context,
                            arm.guard,
                            type_params,
                            out,
                        );
                        collect_type_param_layout_queries_in_expr(
                            context,
                            arm.value,
                            type_params,
                            out,
                        );
                    }
                }
                _ => {}
            }
        }

        fn collect_type_param_layout_queries_in_stmt(
            context: &SideTableContext<'_>,
            stmt_handle: syntax_trees::statement::StatementHandle,
            type_params: &[SymbolId],
            out: &mut Vec<(SymbolId, LayoutMeasurement)>,
        ) {
            use syntax_trees::statement::{StatementNode, TransitionGuardNode};
            let syntax = context.syntax;
            match syntax.statements.statement(stmt_handle) {
                StatementNode::LocalData(local_handle) => {
                    let local = syntax.statements.local_data(*local_handle);
                    collect_type_param_layout_queries_in_expr(
                        context,
                        local.initial_value,
                        type_params,
                        out,
                    );
                }
                StatementNode::Assignment(assignment) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        assignment.target,
                        type_params,
                        out,
                    );
                    collect_type_param_layout_queries_in_expr(
                        context,
                        assignment.value,
                        type_params,
                        out,
                    );
                }
                StatementNode::Call(call) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        call.expression,
                        type_params,
                        out,
                    );
                }
                StatementNode::Expression(expr) => {
                    collect_type_param_layout_queries_in_expr(context, *expr, type_params, out);
                }
                StatementNode::Transition(transition_handle) => {
                    let transition = syntax.statements.transition(*transition_handle);
                    if let TransitionGuardNode::When(expr) = transition.guard {
                        collect_type_param_layout_queries_in_expr(context, expr, type_params, out);
                    }
                    if let Some(expr) = syntax
                        .statements
                        .transition_target(transition.target)
                        .expression()
                    {
                        collect_type_param_layout_queries_in_expr(context, expr, type_params, out);
                    }
                }
                _ => {}
            }
        }

        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        let u64_value_type = ValueType::plain(ScalarType::Integer(u64_type));
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let type_params: Vec<SymbolId> = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters)
                .iter()
                .filter_map(|tp| match tp.kind {
                    TypeParameterKind::Type => {
                        input.resolved.parameter_symbol(tp.name.source_span())
                    }
                    _ => None,
                })
                .collect();
            if type_params.is_empty() {
                continue;
            }
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let mut used_queries = Vec::new();
            for &stmt_handle in input.syntax.items.statements(entry_state.statements) {
                collect_type_param_layout_queries_in_stmt(
                    &context,
                    stmt_handle,
                    &type_params,
                    &mut used_queries,
                );
            }
            if used_queries.is_empty() {
                continue;
            }

            let mut parameters = Vec::new();
            let mut formal_names = Vec::new();
            let mut params_ok = true;
            for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                let param = input.syntax.items.state_parameter(param_handle);
                let Some(param_ty) =
                    context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(entry_id, param.type_reference, ty, &[])
                                .ok()
                                .flatten()
                        })
                else {
                    params_ok = false;
                    break;
                };
                if matches!(param_ty, ValueType::Rigid(_)) {
                    params_ok = false;
                    break;
                }
                parameters.push(param_ty);
                formal_names.push(param.name.as_str(input.syntax).to_owned());
            }
            if !params_ok {
                continue;
            }
            let result_type = if entry_state.return_type.is_valid() {
                let Some(ret_ty) = context
                    .type_reference_type(entry_state.return_type)
                    .and_then(|ty| {
                        context
                            .lower_type_for_reference(entry_id, entry_state.return_type, ty, &[])
                            .ok()
                    })
                else {
                    continue;
                };
                if matches!(ret_ty, Some(ValueType::Rigid(_))) {
                    continue;
                }
                ret_ty
            } else {
                None
            };

            let synthetic_base = parameters.len();
            let mut open_slots = Vec::with_capacity(used_queries.len());
            for (offset, &(sym, measurement)) in used_queries.iter().enumerate() {
                let slot_idx = synthetic_base + offset;
                parameters.push(u64_value_type);
                formal_names.push(format!("__layout_{offset}"));
                open_slots.push((sym, measurement, slot_idx));
            }

            let mut signature = Signature::unread();
            signature.parameters = parameters;
            signature.result = result_type;
            let formal_values = signature.formal_values();
            let layout_value_bindings: Vec<_> = open_slots
                .iter()
                .filter_map(|&(sym, measurement, slot_idx)| {
                    Some((sym, measurement, formal_values[slot_idx]?))
                })
                .collect();

            let mut requires_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            for contract in input
                .syntax
                .items
                .capability_contracts(entry_state.contracts)
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            signature.requires = contracts::lower_open_generic_layout_requires(
                &context,
                entry_id,
                &formal_names,
                &signature,
                &requires_facts,
                &layout_value_bindings,
            );

            let mut signatures = IdTable::default();
            signatures.push(signature);
            let Ok(body) = bodies::lower_open_generic_layout_body(
                &mut context,
                &signatures,
                entry_id,
                handle,
                &entry_state,
                &[],
                open_slots,
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(body);
            let empty_callables = crate::callables::CallableNamespace::default();
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                Some(entry_id),
                &mut [],
                &[],
                &check_bodies,
                &signatures,
                &[],
                &context.records,
                &empty_callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &context.nominal,
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration).is_err() {
                continue;
            }
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            let machine_names = terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: formal_names,
                ..Default::default()
            };
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(machine_names);
            elaboration.names = names;
            elaboration.callback_bound_violations = context.callback_bound_violations.clone();
            elaboration.boundary_display_names = context.boundary_display_names.clone();
            elaboration
                .boundary_display_names
                .sort_unstable_by_key(|(id, _)| *id);

            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1c. Open width-generic `ensures` and width-indexed domain cast checks.
    if !primary_generic_machines.is_empty() {
        let context = SideTableContext::new(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
        );
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        let u64_value_type = ValueType::plain(ScalarType::Integer(u64_type));
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let entry_state = input.syntax.items.state(state_handles[0]);
            let const_params: Vec<(SymbolId, String)> = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters)
                .iter()
                .filter_map(|tp| match tp.kind {
                    TypeParameterKind::Const { .. } => Some((
                        input.resolved.parameter_symbol(tp.name.source_span())?,
                        tp.name.as_str(input.syntax).to_owned(),
                    )),
                    _ => None,
                })
                .collect();
            if const_params.is_empty() {
                continue;
            }
            let mut requires_facts: Vec<ProofFact> = Vec::new();
            let mut ensures_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
                .iter()
                .chain(
                    input
                        .syntax
                        .items
                        .capability_contracts(entry_state.contracts)
                        .iter(),
                )
            {
                match contract.kind {
                    CapabilityContractKind::Requires => {
                        requires_facts
                            .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                    }
                    CapabilityContractKind::Ensures => {
                        ensures_facts
                            .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                    }
                    _ => {}
                }
            }
            let stmts = input.syntax.items.statements(entry_state.statements);

            // (a) Single-expression `u64` machine returning a const param (e.g. `width<T, const W> -> u64 ensures result == 13u64 { W }`).
            if !ensures_facts.is_empty()
                && entry_state.return_type.is_valid()
                && context.type_reference_type(entry_state.return_type)
                    == Some(typed_trees::side_table::TypeId::U64)
                && let [stmt_handle] = stmts
            {
                let tail_expr = match input.syntax.statements.statement(*stmt_handle) {
                    syntax_trees::statement::StatementNode::Expression(e) => Some(*e),
                    syntax_trees::statement::StatementNode::Transition(t_handle)
                        if matches!(
                            input.syntax.statements.transition(*t_handle).guard,
                            syntax_trees::statement::TransitionGuardNode::Always
                        ) =>
                    {
                        let t = input.syntax.statements.transition(*t_handle);
                        match input.syntax.statements.transition_target(t.target) {
                            syntax_trees::statement::TransitionTargetNode::Value(e) => Some(*e),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(expr) = tail_expr
                    && let syntax_trees::expression::ExpressionNode::Name {
                        members,
                        application: None,
                    } = input.syntax.expressions.expression(expr)
                    && let [ident] = input.syntax.expressions.identifier_path_members(*members)
                    && let Some(param_pos) = const_params
                        .iter()
                        .position(|(_, name)| name == ident.as_str(input.syntax))
                {
                    let formal_names: Vec<String> =
                        const_params.iter().map(|(_, n)| n.clone()).collect();
                    let parameters = vec![u64_value_type; const_params.len()];
                    let mut signature = Signature::unread();
                    signature.parameters = parameters.clone();
                    signature.result = Some(u64_value_type);
                    signature.requires = contracts::lower_generic_width_requires(
                        &context,
                        entry_id,
                        &formal_names,
                        &signature,
                        &requires_facts,
                    );
                    let formal_values = signature.formal_values();
                    let result_val = ValueId::new(1).expect("result value id");
                    let mut ensures_clauses = Vec::new();
                    for fact in &ensures_facts {
                        if let ProofFact::Expression(fact_expr) = fact
                            && let syntax_trees::expression::ExpressionNode::Binary(binary) =
                                input.syntax.expressions.expression(*fact_expr)
                            && binary.operator == syntax_trees::expression::BinaryOperator::Equal
                        {
                            let eval_side = |h: syntax_trees::expression::ExpressionHandle| -> Option<semantic_vocabulary::ScalarTerm> {
                                match input.syntax.expressions.expression(h) {
                                    syntax_trees::expression::ExpressionNode::Name { members: m, application: None } => {
                                        let [id] = input.syntax.expressions.identifier_path_members(*m) else { return None; };
                                        let s = id.as_str(input.syntax);
                                        if s == "result" {
                                            Some(semantic_vocabulary::ScalarTerm::Value {
                                                id: result_val,
                                                scalar_type: ScalarType::Integer(u64_type),
                                            })
                                        } else if let Some(pos) = formal_names.iter().position(|n| n == s) {
                                            formal_values.get(pos).copied().flatten().map(|id| {
                                                semantic_vocabulary::ScalarTerm::Value {
                                                    id,
                                                    scalar_type: ScalarType::Integer(u64_type),
                                                }
                                            })
                                        } else {
                                            None
                                        }
                                    }
                                    syntax_trees::expression::ExpressionNode::Integer(lit) => {
                                        let big = lit.value_bignum()?;
                                        semantic_vocabulary::ScalarTerm::integer_literal(u64_type, big).ok()
                                    }
                                    _ => None,
                                }
                            };
                            if let (Some(lhs), Some(rhs)) =
                                (eval_side(binary.left), eval_side(binary.right))
                                && let Ok(eq) = crate::canonical::equal(lhs, rhs, entry_id)
                            {
                                ensures_clauses.push(eq);
                            }
                        }
                    }
                    if !ensures_clauses.is_empty() {
                        signature.ensures = ensures_clauses;
                        let mut signatures = IdTable::default();
                        signatures.push(signature);
                        let mut bodies = IdTable::default();
                        bodies.push(Body {
                            assembly_target_requirement: Default::default(),
                            slots: parameters,
                            statements: vec![Statement::Arm {
                                guard: ArmGuard::Always,
                                target: Target::Value(crate::body::Expression {
                                    call_context: None,
                                    kind: crate::body::ExpressionKind::Slot(param_pos),
                                    result: Some(u64_value_type),
                                    source: SourceOrigin::Authored(
                                        input.syntax.expressions.source_span(expr),
                                    ),
                                }),
                                source: SourceOrigin::Authored(machine_def.name.source_span()),
                            }],
                            has_selected_call: false,
                        });
                        let empty_records = IdTable::default();
                        let empty_callables = crate::callables::CallableNamespace::default();
                        let empty_boundaries =
                            crate::declare::boundaries::BoundaryNamespace::default();
                        let empty_field_openings =
                            crate::read::field_openings::FieldOpenings::default();
                        if let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                            Some(entry_id),
                            &mut [],
                            &[],
                            &bodies,
                            &signatures,
                            &[],
                            &empty_records,
                            &empty_callables,
                            &empty_boundaries,
                            &empty_field_openings,
                            &[],
                            &[],
                            &[],
                            &[],
                            &[],
                            terminal_codec::TerminalPublication::Portable,
                        ) && crate::elaboration::finish_side_table_storage(
                            entry_id,
                            &mut elaboration,
                        )
                        .is_ok()
                        {
                            attach_single_form_declaration_and_envelope(
                                &mut elaboration,
                                entry_id,
                                machine_def.name.as_str(input.syntax),
                                "entry",
                            );
                            let mut names = terminal_check_tables::CheckingRows::default();
                            names.push(terminal_check_tables::names::MachineNames {
                                machine: machine_def.name.as_str(input.syntax).to_owned(),
                                declared: Some(machine_def.name.source_span()),
                                state: String::from("entry"),
                                formals: formal_names,
                                ..Default::default()
                            });
                            elaboration.names = names;
                            let symbol_idx = input
                                .resolved
                                .item_symbol(input.dense_index, handle)
                                .map_or(idx as u32 + 1, |s| s.raw());
                            forms.push(terminal_check_tables::compilation::GenericForms {
                                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                                name: machine_def.name.as_str(input.syntax).to_owned(),
                                forms: Ok(vec![elaboration]),
                                applies: Some(Vec::new()),
                            });
                        }
                    }
                }
            }

            // (b) Width-indexed domain entry cast `x as +Tag` inside a width-generic machine.
            if let [stmt_handle] = stmts {
                let tail_expr = match input.syntax.statements.statement(*stmt_handle) {
                    syntax_trees::statement::StatementNode::Expression(e) => Some(*e),
                    syntax_trees::statement::StatementNode::Transition(t_handle)
                        if matches!(
                            input.syntax.statements.transition(*t_handle).guard,
                            syntax_trees::statement::TransitionGuardNode::Always
                        ) =>
                    {
                        let t = input.syntax.statements.transition(*t_handle);
                        match input.syntax.statements.transition_target(t.target) {
                            syntax_trees::statement::TransitionTargetNode::Value(e) => Some(*e),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(cast_expr) = tail_expr
                    && let syntax_trees::expression::ExpressionNode::Cast(cast_handle) =
                        input.syntax.expressions.expression(cast_expr)
                    && let cast = input.syntax.expressions.cast(*cast_handle)
                    && !cast.semantic_domain.is_empty()
                    && matches!(
                        cast.form,
                        language_core::cast_form::CastForm::Entry(entry_form)
                            if entry_form.kind == language_core::cast_form::CastEntryKind::Add
                    )
                    && let Some(symbol) = input
                        .resolved
                        .expression_symbol(input.dense_index, cast_expr)
                    && let Some(domain_name) = input.resolved.domain_name(symbol.raw())
                    && let Some(item_handle) = context.item_for_symbol(symbol.raw())
                    && let Item::Domain(domain_def) = input.syntax.items.item(item_handle)
                    && let Some(width_param_name) =
                        contracts::domain_width_param_name(&context, domain_def)
                    && const_params.len() == 1
                {
                    let formal_names = vec![const_params[0].1.clone()];
                    let parameters = vec![u64_value_type];
                    let mut signature = Signature::unread();
                    signature.parameters = parameters.clone();
                    signature.result = Some(u64_value_type);
                    signature.requires = contracts::lower_generic_width_requires(
                        &context,
                        entry_id,
                        &formal_names,
                        &signature,
                        &requires_facts,
                    );
                    let width_val = signature
                        .formal_values()
                        .first()
                        .copied()
                        .flatten()
                        .expect("width formal value id");
                    let width_term = semantic_vocabulary::ScalarTerm::Value {
                        id: width_val,
                        scalar_type: ScalarType::Integer(u64_type),
                    };
                    let const_bindings =
                        vec![(width_param_name, width_term, ScalarType::Integer(u64_type))];
                    if let Ok(clauses) = contracts::lower_domain_entry_clauses(
                        &context,
                        entry_id,
                        &[],
                        domain_def,
                        ScalarType::Integer(u64_type),
                        const_bindings,
                    ) && !clauses.is_empty()
                    {
                        let carrier_label = format!("u<{}>", const_params[0].1);
                        let stated = contracts::format_domain_membership_statement(
                            &context,
                            Some(domain_def),
                            Some(&carrier_label),
                            Some(const_params[0].1.to_string()),
                            domain_name,
                            &[],
                        );
                        let source =
                            SourceOrigin::Authored(input.syntax.expressions.source_span(cast_expr));
                        let mut signatures = IdTable::default();
                        signatures.push(signature);
                        let mut bodies = IdTable::default();
                        bodies.push(Body {
                            assembly_target_requirement: Default::default(),
                            slots: parameters,
                            statements: vec![Statement::Arm {
                                guard: ArmGuard::Always,
                                target: Target::Value(crate::body::Expression {
                                    call_context: None,
                                    kind: crate::body::ExpressionKind::Establish {
                                        operand: Box::new(crate::body::Expression {
                                            call_context: None,
                                            kind: crate::body::ExpressionKind::Slot(0),
                                            result: Some(u64_value_type),
                                            source,
                                        }),
                                        clauses,
                                        const_values: Vec::new(),
                                        stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(stated),
                                    },
                                    result: Some(u64_value_type),
                                    source,
                                }),
                                source,
                            }],
                            has_selected_call: false,
                        });
                        let empty_records = IdTable::default();
                        let empty_callables = crate::callables::CallableNamespace::default();
                        let empty_boundaries =
                            crate::declare::boundaries::BoundaryNamespace::default();
                        let empty_field_openings =
                            crate::read::field_openings::FieldOpenings::default();
                        if let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                            Some(entry_id),
                            &mut [],
                            &[],
                            &bodies,
                            &signatures,
                            &[],
                            &empty_records,
                            &empty_callables,
                            &empty_boundaries,
                            &empty_field_openings,
                            &[],
                            &[],
                            &[],
                            &[],
                            &[],
                            terminal_codec::TerminalPublication::Portable,
                        ) && crate::elaboration::finish_side_table_storage(
                            entry_id,
                            &mut elaboration,
                        )
                        .is_ok()
                        {
                            attach_single_form_declaration_and_envelope(
                                &mut elaboration,
                                entry_id,
                                machine_def.name.as_str(input.syntax),
                                "entry",
                            );
                            let mut names = terminal_check_tables::CheckingRows::default();
                            names.push(terminal_check_tables::names::MachineNames {
                                machine: machine_def.name.as_str(input.syntax).to_owned(),
                                declared: Some(machine_def.name.source_span()),
                                state: String::from("entry"),
                                formals: formal_names,
                                ..Default::default()
                            });
                            elaboration.names = names;
                            let symbol_idx = input
                                .resolved
                                .item_symbol(input.dense_index, handle)
                                .map_or(idx as u32 + 1, |s| s.raw());
                            forms.push(terminal_check_tables::compilation::GenericForms {
                                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                                name: machine_def.name.as_str(input.syntax).to_owned(),
                                forms: Ok(vec![elaboration]),
                                applies: Some(Vec::new()),
                            });
                        }
                    }
                }
            }
        }
    }

    // 1d. Open carrier-family generic machine checks (e.g. `requires |integer|::is_integer::<T>()`
    //     or `requires |integer|::is_fixed_width_integer::<T>()`).
    if !primary_generic_machines.is_empty() {
        let mut root_by_symbol: arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle> =
            arena::FlatFnvMap::with_capacity(input.syntax.roots.items.len());
        for &item in &input.syntax.roots.items {
            if let Some(sym) = input.resolved.item_symbol(input.dense_index, item) {
                root_by_symbol.insert(sym.raw(), item);
            }
        }
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let type_params = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters);
            if type_params.len() != 1 || !matches!(type_params[0].kind, TypeParameterKind::Type) {
                continue;
            }
            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let mut requires_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
                .iter()
                .chain(
                    input
                        .syntax
                        .items
                        .capability_contracts(entry_state.contracts)
                        .iter(),
                )
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            if requires_facts.is_empty() {
                continue;
            }
            fn detect_carrier_family(
                input: &SideTableLoweringInput<'_>,
                root_by_symbol: &arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>,
                owner_source_id: source_text::SourceId,
                expr: syntax_trees::expression::ExpressionHandle,
                depth: usize,
            ) -> Option<&'static str> {
                if !expr.is_valid() || depth >= 16 {
                    return None;
                }
                match input.syntax.expressions.expression(expr) {
                    syntax_trees::expression::ExpressionNode::Binary(b)
                        if b.operator == syntax_trees::expression::BinaryOperator::And =>
                    {
                        detect_carrier_family(
                            input,
                            root_by_symbol,
                            owner_source_id,
                            b.left,
                            depth + 1,
                        )
                        .or_else(|| {
                            detect_carrier_family(
                                input,
                                root_by_symbol,
                                owner_source_id,
                                b.right,
                                depth + 1,
                            )
                        })
                    }
                    syntax_trees::expression::ExpressionNode::Call(call) => {
                        let sym = input
                            .resolved
                            .expression_symbol(input.dense_index, expr)
                            .or_else(|| {
                                input
                                    .dense_index
                                    .expression_slot(expr)
                                    .and_then(|slot| input.typed.call_target_for_expression(slot))
                                    .and_then(SymbolId::new)
                            })
                            .or_else(|| {
                                call.callee
                                    .is_valid()
                                    .then(|| {
                                        input
                                            .resolved
                                            .expression_symbol(input.dense_index, call.callee)
                                    })
                                    .flatten()
                            })?;
                        let &item = root_by_symbol.get(sym.raw())?;
                        let Item::Machine(m) = input.syntax.items.item(item) else {
                            return None;
                        };
                        if m.name.source_span().source_id == owner_source_id {
                            return None;
                        }
                        match m.name.as_str(input.syntax) {
                            "is_integer" => Some("is_integer"),
                            "is_signed_integer" => Some("is_signed_integer"),
                            "is_unsigned_integer" => Some("is_unsigned_integer"),
                            "is_fixed_width_integer" => Some("is_fixed_width_integer"),
                            _ => None,
                        }
                    }
                    _ => None,
                }
            }
            fn has_unqualified_premise(
                input: &SideTableLoweringInput<'_>,
                expr: syntax_trees::expression::ExpressionHandle,
                depth: usize,
            ) -> bool {
                if !expr.is_valid() || depth >= 16 {
                    return false;
                }
                match input.syntax.expressions.expression(expr) {
                    syntax_trees::expression::ExpressionNode::Binary(b)
                        if b.operator == syntax_trees::expression::BinaryOperator::And =>
                    {
                        has_unqualified_premise(input, b.left, depth + 1)
                            || has_unqualified_premise(input, b.right, depth + 1)
                    }
                    syntax_trees::expression::ExpressionNode::Unary(u)
                        if u.operator == syntax_trees::expression::UnaryOperator::LogicalNot =>
                    {
                        matches!(
                            input.syntax.expressions.expression(u.operand),
                            syntax_trees::expression::ExpressionNode::Member(m_handle)
                                if input
                                    .syntax
                                    .expressions
                                    .member(*m_handle)
                                    .member
                                    .as_str(input.syntax)
                                    == "qualified"
                        )
                    }
                    _ => false,
                }
            }
            let owner_source_id = machine_def.name.source_span().source_id;
            let Some(family) = requires_facts.iter().find_map(|fact| match fact {
                ProofFact::Expression(e) => {
                    detect_carrier_family(&input, &root_by_symbol, owner_source_id, *e, 0)
                }
                _ => None,
            }) else {
                continue;
            };
            let establishes_unqualified = requires_facts.iter().any(|fact| match fact {
                ProofFact::Expression(e) => has_unqualified_premise(&input, *e, 0),
                _ => false,
            });
            if !establishes_unqualified {
                let stmts = input.syntax.items.statements(entry_state.statements);
                let calls_fixed_width_query = stmts.iter().any(|&stmt| {
                    let expr = match input.syntax.statements.statement(stmt) {
                        syntax_trees::statement::StatementNode::Expression(e) => Some(*e),
                        syntax_trees::statement::StatementNode::Transition(t_handle) => input
                            .syntax
                            .statements
                            .transition_target(input.syntax.statements.transition(*t_handle).target)
                            .expression(),
                        _ => None,
                    };
                    let Some(expr) = expr else {
                        return false;
                    };
                    let syntax_trees::expression::ExpressionNode::Call(call) =
                        input.syntax.expressions.expression(expr)
                    else {
                        return false;
                    };
                    let sym = input
                        .resolved
                        .expression_symbol(input.dense_index, expr)
                        .or_else(|| {
                            call.callee
                                .is_valid()
                                .then(|| {
                                    input
                                        .resolved
                                        .expression_symbol(input.dense_index, call.callee)
                                })
                                .flatten()
                        });
                    sym.and_then(|s| root_by_symbol.get(s.raw()).copied())
                        .is_some_and(|item| {
                            matches!(input.syntax.items.item(item), Item::Machine(m)
                            if m.name.source_span().source_id != owner_source_id
                                && matches!(
                                    m.name.as_str(input.syntax),
                                    "width_bits" | "min" | "max" | "is_signed"
                                ))
                        })
                });
                if calls_fixed_width_query {
                    return Err(crate::reject(
                        entry_id,
                        SourceOrigin::Authored(machine_def.name.source_span()),
                        "integer carrier query requires `carrier().fixed_width && !carrier().qualified`",
                    ));
                }
            }

            let rep_ty = if family == "is_signed_integer" {
                typed_trees::side_table::TypeId::I8
            } else {
                typed_trees::side_table::TypeId::U8
            };
            let spec_args = [rep_ty.raw()];
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            let mut parameters = Vec::new();
            let mut formal_names = Vec::new();
            let mut params_ok = true;
            for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                let param = input.syntax.items.state_parameter(param_handle);
                let Some(param_ty) =
                    context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(
                                    entry_id,
                                    param.type_reference,
                                    ty,
                                    &spec_args,
                                )
                                .ok()
                                .flatten()
                        })
                else {
                    params_ok = false;
                    break;
                };
                if matches!(param_ty, ValueType::Rigid(_)) {
                    params_ok = false;
                    break;
                }
                parameters.push(param_ty);
                formal_names.push(param.name.as_str(input.syntax).to_owned());
            }
            if !params_ok {
                continue;
            }
            let result_type = if entry_state.return_type.is_valid() {
                let Some(ret_ty) = context
                    .type_reference_type(entry_state.return_type)
                    .and_then(|ty| {
                        context
                            .lower_type_for_reference(
                                entry_id,
                                entry_state.return_type,
                                ty,
                                &spec_args,
                            )
                            .ok()
                    })
                else {
                    continue;
                };
                if matches!(ret_ty, Some(ValueType::Rigid(_))) {
                    continue;
                }
                ret_ty
            } else {
                None
            };
            let mut signature = Signature::unread();
            signature.parameters = parameters;
            signature.result = result_type;
            let mut signatures = IdTable::default();
            signatures.push(signature);
            let Ok(body) = bodies::lower_open_generic_layout_body(
                &mut context,
                &signatures,
                entry_id,
                handle,
                &entry_state,
                &spec_args,
                Vec::new(),
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(body);
            let empty_callables = crate::callables::CallableNamespace::default();
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                Some(entry_id),
                &mut [],
                &[],
                &check_bodies,
                &signatures,
                &[],
                &context.records,
                &empty_callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &context.nominal,
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration).is_err() {
                continue;
            }
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: formal_names,
                ..Default::default()
            });
            elaboration.names = names;
            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1d. Open static-callback generic template checks (requirements, ensures,
    // crash ceilings, and opaque `F::ensures(...)` result relations).
    if !primary_generic_machines.is_empty() {
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            if machine_def.bodyless || machine_def.boundary {
                continue;
            }
            let type_params = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters);
            if type_params.is_empty()
                || !type_params
                    .iter()
                    .all(|tp| matches!(tp.kind, TypeParameterKind::Const { .. }))
            {
                continue;
            }
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            let mut data_items = Vec::new();
            let mut machine_sources = Vec::new();
            let mut boundary_items = Vec::new();
            let mut nested_in_conformance = Vec::new();
            for &root_item in &input.syntax.roots.items {
                context.bind_root_machine(root_item);
                declarations::index_item_tree(
                    &mut context,
                    root_item,
                    None,
                    false,
                    &mut data_items,
                    &mut machine_sources,
                    &mut boundary_items,
                    &mut nested_in_conformance,
                );
            }
            let mut visiting_data = Vec::new();
            let mut lowered_monomorphic_data = Vec::new();
            for &(symbol_id, data_handle) in &data_items {
                let Item::Data(data_def) = input.syntax.items.item(data_handle) else {
                    continue;
                };
                if !data_def.type_parameters.is_empty()
                    || data_def.generic_instance.is_some()
                    || !is_primary_source(data_def.name.source_span().source_id)
                {
                    continue;
                }
                let _ = declarations::lower_monomorphic_data_topological(
                    &mut context,
                    entry_id,
                    symbol_id,
                    data_handle,
                    &data_items,
                    &[],
                    &mut visiting_data,
                    &mut lowered_monomorphic_data,
                );
                visiting_data.clear();
            }

            let mut binder_entries: Vec<(
                SymbolId,
                String,
                syntax_trees::item::StateSignatureHandle,
            )> = Vec::new();
            let mut all_callback_binders = true;
            for tp in type_params {
                let TypeParameterKind::Const { type_reference } = tp.kind else {
                    all_callback_binders = false;
                    break;
                };
                let Some(param_sym) = input.resolved.parameter_symbol(tp.name.source_span()) else {
                    all_callback_binders = false;
                    break;
                };
                let Some(sig_handle) =
                    declarations::resolve_callback_bound_signature_handle(&context, type_reference)
                else {
                    all_callback_binders = false;
                    break;
                };
                binder_entries.push((
                    param_sym,
                    tp.name.as_str(input.syntax).to_owned(),
                    sig_handle,
                ));
            }
            if !all_callback_binders || binder_entries.is_empty() {
                continue;
            }

            // Build abstract requirement signatures for each static callback binder
            // (`MachineId(2)`, `MachineId(3)`, ...), keeping `MachineId(1)` for the
            // open generic template itself.
            let mut requirement_ids: Vec<MachineId> = Vec::with_capacity(binder_entries.len());
            let mut requirement_sigs: Vec<(SymbolId, String, Signature)> =
                Vec::with_capacity(binder_entries.len());
            let mut binders_ok = true;
            for (binder_offset, (param_sym, binder_name, sig_handle)) in
                binder_entries.iter().enumerate()
            {
                let req_id = MachineId::new((binder_offset as u64) + 2)
                    .expect("nonzero requirement machine id");
                let state_sig = input.syntax.items.state_signature(*sig_handle).clone();
                let param_handles = input
                    .syntax
                    .items
                    .state_parameters(state_sig.parameters)
                    .to_vec();
                let mut parameters = Vec::with_capacity(param_handles.len());
                let mut erased = Vec::new();
                let mut borrowed = Vec::new();
                let mut sig_ok = true;
                for param_handle in param_handles {
                    let param = input.syntax.items.state_parameter(param_handle);
                    let Some(raw_ty) = context.type_reference_type(param.type_reference) else {
                        sig_ok = false;
                        break;
                    };
                    let Ok(Some(value_type)) =
                        context.lower_parameter_carrier(req_id, param.type_reference, raw_ty, &[])
                    else {
                        sig_ok = false;
                        break;
                    };
                    if matches!(value_type, ValueType::Rigid(_)) {
                        sig_ok = false;
                        break;
                    }
                    let position = parameters.len();
                    if param.relevance == language_core::BindingRelevance::Erased {
                        erased.push(position);
                    }
                    let (access, is_slice_ref) =
                        if let syntax_trees::types::TypeReferenceNode::Reference {
                            access,
                            referee,
                            ..
                        } = input
                            .syntax
                            .type_references
                            .type_reference(param.type_reference)
                        {
                            let is_slice = matches!(
                                input.syntax.type_references.type_reference(*referee),
                                syntax_trees::types::TypeReferenceNode::Slice { .. }
                            );
                            (Some(*access), is_slice)
                        } else {
                            (context.reference_access(raw_ty), false)
                        };
                    if let Some(access) = access {
                        let (referent, home) = if is_slice_ref {
                            (crate::body::BorrowedReferent::Slice, None)
                        } else {
                            let home = match value_type {
                                ValueType::Scalar(scalar, qualification) => {
                                    context.intern_scalar_element_record(scalar, qualification);
                                    Some(context.scalar_home_identity(scalar, qualification))
                                }
                                _ => None,
                            };
                            (crate::body::BorrowedReferent::Value, home)
                        };
                        borrowed.push(crate::body::Borrowed {
                            position,
                            proof_fields: Vec::new(),
                            access,
                            referent,
                            regions: crate::body::Regions::NONE,
                            home,
                        });
                    }
                    parameters.push(value_type);
                }
                if !sig_ok {
                    binders_ok = false;
                    break;
                }
                let result = if state_sig.return_type.is_valid() {
                    let Some(ret_ty) = context.type_reference_type(state_sig.return_type) else {
                        binders_ok = false;
                        break;
                    };
                    let Ok(lowered) = context.lower_type_for_reference(
                        req_id,
                        state_sig.return_type,
                        ret_ty,
                        &[],
                    ) else {
                        binders_ok = false;
                        break;
                    };
                    if matches!(lowered, Some(ValueType::Rigid(_))) {
                        binders_ok = false;
                        break;
                    }
                    lowered
                } else {
                    None
                };
                let reaches = if !state_sig.service_reaches.is_empty() {
                    crate::body::Ceiling::Authored(
                        context.lower_service_reaches(state_sig.service_reaches),
                    )
                } else if !state_sig.service_reach_keyword_source_spans.is_empty() {
                    crate::body::Ceiling::Authored(Vec::new())
                } else {
                    crate::body::Ceiling::Inferred
                };
                let mut req_sig = crate::body::Signature {
                    operational: crate::body::OperationalCeilings {
                        suspension: Some(state_sig.suspends),
                        blocking: Some(state_sig.blocks),
                        must_suspend: state_sig.suspend_modality
                            == language_core::OperationalModality::Must,
                        must_block: state_sig.block_modality
                            == language_core::OperationalModality::Must,
                        must_crash: false,
                    },
                    parameters,
                    erased,
                    borrowed,
                    result,
                    membership_requires: Vec::new(),
                    membership_ensures: Vec::new(),
                    termination_premises: Vec::new(),
                    content_ensures: Vec::new(),
                    requires: Vec::new(),
                    ensures: Vec::new(),
                    crashes: crate::body::CrashCeiling::DeclaredNone,
                    reaches,
                    invokes: crate::body::Ceiling::Authored(Vec::new()),
                    // On an open callback template, termination premises on a `terminates?`
                    // callback are discharged at each specialization site via
                    // `CallbackDependencies::has_unmet_termination_premise`; treating the
                    // abstract binder as terminating here keeps template checking focused
                    // on fixed non-terminating calls and logical/crash contracts.
                    termination: crate::body::Termination::Promised,
                    ranking: None,
                };
                if contracts::lower_state_signature_contracts(
                    &mut context,
                    req_id,
                    &[],
                    *sig_handle,
                    &mut req_sig,
                    None,
                )
                .is_err()
                {
                    binders_ok = false;
                    break;
                }
                requirement_ids.push(req_id);
                requirement_sigs.push((*param_sym, binder_name.clone(), req_sig.clone()));
                context
                    .open_callback_binders
                    .push((*param_sym, req_id, req_sig));
            }
            if !binders_ok {
                continue;
            }

            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let owner_symbol = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            let Ok(owner_sig) = declarations::lower_machine_signature(
                &mut context,
                entry_id,
                None,
                owner_symbol,
                machine_def,
                Some(&entry_state),
            ) else {
                continue;
            };
            let mut signatures = IdTable::default();
            signatures.push(owner_sig);
            for (_, _, req_sig) in &requirement_sigs {
                signatures.push(req_sig.clone());
            }

            let (requires_texts, ensures_texts) = context.take_machine_contract_texts(entry_id);
            let formal_names: Vec<String> = input
                .syntax
                .items
                .state_parameters(entry_state.parameters)
                .iter()
                .map(|&param_handle| {
                    input
                        .syntax
                        .items
                        .state_parameter(param_handle)
                        .name
                        .as_str(input.syntax)
                        .to_owned()
                })
                .collect();
            let mut owner_names = terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: formal_names,
                requires: requires_texts,
                ensures: ensures_texts,
                ..Default::default()
            };
            let Ok(owner_body) = bodies::lower_open_generic_callback_body(
                &mut context,
                &signatures,
                entry_id,
                handle,
                &entry_state,
                &mut owner_names,
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(owner_body);
            for (_, _, req_sig) in &requirement_sigs {
                check_bodies.push(Body {
                    assembly_target_requirement: Default::default(),
                    slots: req_sig.parameters.clone(),
                    statements: Vec::new(),
                    has_selected_call: false,
                });
            }

            let mut planned_declarations = Vec::with_capacity(1 + requirement_sigs.len());
            planned_declarations.push(PlannedDeclaration {
                member_path: None,
                machine: entry_id,
                origin: Some(SourceOrigin::Authored(machine_def.name.source_span())),
                name: machine_def.name.as_str(input.syntax),
                state: "entry",
                scalar: None,
                nominal: None,
            });
            for (offset, (_, binder_name, _)) in requirement_sigs.iter().enumerate() {
                let req_id = requirement_ids[offset];
                planned_declarations.push(PlannedDeclaration {
                    member_path: None,
                    machine: req_id,
                    origin: None,
                    name: binder_name.as_str(),
                    state: "entry",
                    scalar: None,
                    nominal: None,
                });
            }

            let empty_callables = crate::callables::CallableNamespace::default();
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program_with_options(
                None,
                &mut planned_declarations,
                &context.scalar_applications,
                &check_bodies,
                &signatures,
                &[],
                &context.records,
                &requirement_ids,
                None,
                &empty_callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &context.nominal,
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration).is_err() {
                continue;
            }
            // Register any services referenced by the open template or its binder
            // requirements (e.g. `reaches Clock`) so Stage 06's envelope validator
            // finds every `ServiceId` in `module.interfaces.services`.
            if !context.service_keys.is_empty() {
                let mut svc_identities =
                    std::mem::take(&mut elaboration.module.identities).into_builder();
                for (index, key) in context.service_keys.iter().enumerate() {
                    let svc_id = semantic_vocabulary::ServiceId::new((index as u64) + 1)
                        .expect("nonzero service id");
                    let name = match key {
                        context::ServiceKey::Declaration(owner)
                        | context::ServiceKey::Applied(owner, _) => context
                            .item_for_symbol(owner.raw())
                            .and_then(|item| match input.syntax.items.item(item) {
                                Item::Trait(trait_def) => {
                                    Some(trait_def.name.as_str(input.syntax).to_owned())
                                }
                                _ => None,
                            })
                            .unwrap_or_else(|| format!("service#{}", svc_id.get())),
                        context::ServiceKey::Intrinsic(intrinsic) => intrinsic.name().to_owned(),
                        context::ServiceKey::Unresolved(_) => format!("service#{}", svc_id.get()),
                    };
                    let identity = svc_identities.intern(&name);
                    elaboration
                        .module
                        .interfaces
                        .services
                        .push(terminal_psi::ServiceDeclaration {
                            id: svc_id,
                            identity,
                            parents: Vec::new(),
                        });
                }
                elaboration.module.identities = svc_identities.build();
            }
            // Attach opaque callback result-relation equations (`F::ensures(args..., result)`)
            // as `AppliedOperation` rows on `entry_id` so every call to `F` establishes
            // `F::ensures(actuals..., call_result)` in Stage 06.
            let mut applied_ops = Vec::new();
            for (offset, (binder_sym, _, req_sig)) in requirement_sigs.iter().enumerate() {
                let req_id = requirement_ids[offset];
                if !req_sig.erased.is_empty()
                    || req_sig.borrowed.iter().any(|b| b.access.is_exclusive())
                {
                    continue;
                }
                let mut values = Vec::new();
                let mut scalar_count = 0u64;
                let mut place_count = 0u64;
                let mut ok = true;
                for (position, &ty) in req_sig.parameters.iter().enumerate() {
                    if req_sig.borrowed(position).is_some() {
                        let Ok(record) = contracts::callback_subject_record_type(
                            &context, entry_id, req_sig, position, ty,
                        ) else {
                            ok = false;
                            break;
                        };
                        place_count += 1;
                        let place =
                            semantic_vocabulary::PlaceId::new(place_count).expect("nonzero place");
                        values.push(semantic_vocabulary::ClauseValue {
                            carrier: semantic_vocabulary::ClauseCarrier::Structural(record),
                            operand: semantic_vocabulary::ClauseOperand::Input(
                                semantic_vocabulary::StructuralCaseSubject::new(place, Vec::new()),
                            ),
                        });
                    } else {
                        match ty {
                            ValueType::Scalar(scalar_type, _) => {
                                scalar_count += 1;
                                let value = semantic_vocabulary::ValueId::new(scalar_count)
                                    .expect("nonzero value");
                                values.push(semantic_vocabulary::ClauseValue {
                                    carrier: semantic_vocabulary::ClauseCarrier::Scalar(
                                        scalar_type,
                                    ),
                                    operand: semantic_vocabulary::ClauseOperand::Scalar(
                                        semantic_vocabulary::ScalarTerm::value(value, scalar_type),
                                    ),
                                });
                            }
                            ValueType::Record(record, _, _) => {
                                place_count += 1;
                                let place = semantic_vocabulary::PlaceId::new(place_count)
                                    .expect("nonzero place");
                                values.push(semantic_vocabulary::ClauseValue {
                                    carrier: semantic_vocabulary::ClauseCarrier::Structural(record),
                                    operand: semantic_vocabulary::ClauseOperand::Input(
                                        semantic_vocabulary::StructuralCaseSubject::new(
                                            place,
                                            Vec::new(),
                                        ),
                                    ),
                                });
                            }
                            ValueType::Rigid(_) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if !ok {
                    continue;
                }
                if let Some(result_ty) = req_sig.result {
                    match result_ty {
                        ValueType::Scalar(scalar_type, _) => {
                            let value = semantic_vocabulary::ValueId::new(scalar_count + 1)
                                .expect("nonzero result value");
                            values.push(semantic_vocabulary::ClauseValue {
                                carrier: semantic_vocabulary::ClauseCarrier::Scalar(scalar_type),
                                operand: semantic_vocabulary::ClauseOperand::Scalar(
                                    semantic_vocabulary::ScalarTerm::value(value, scalar_type),
                                ),
                            });
                        }
                        ValueType::Record(record, _, _) => {
                            let place = semantic_vocabulary::PlaceId::new(place_count + 1)
                                .expect("nonzero result place");
                            values.push(semantic_vocabulary::ClauseValue {
                                carrier: semantic_vocabulary::ClauseCarrier::Structural(record),
                                operand: semantic_vocabulary::ClauseOperand::Input(
                                    semantic_vocabulary::StructuralCaseSubject::new(
                                        place,
                                        Vec::new(),
                                    ),
                                ),
                            });
                        }
                        ValueType::Rigid(_) => continue,
                    }
                }
                let Ok(arg_count) = u32::try_from(values.len()) else {
                    continue;
                };
                values.push(semantic_vocabulary::ClauseValue {
                    carrier: semantic_vocabulary::ClauseCarrier::Scalar(ScalarType::Boolean),
                    operand: semantic_vocabulary::ClauseOperand::Application {
                        declaration: contracts::callback_result_relation_declaration(*binder_sym),
                        arguments: (0..arg_count).collect(),
                    },
                });
                values.push(semantic_vocabulary::ClauseValue {
                    carrier: semantic_vocabulary::ClauseCarrier::Scalar(ScalarType::Boolean),
                    operand: semantic_vocabulary::ClauseOperand::Scalar(
                        semantic_vocabulary::ScalarTerm::Boolean(true),
                    ),
                });
                applied_ops.push(terminal_check_tables::AppliedOperation {
                    callee: req_id,
                    site: None,
                    statement: semantic_vocabulary::Proposition::DeclarationIdentity(
                        semantic_vocabulary::ClauseIdentity {
                            values,
                            left: arg_count,
                            right: arg_count + 1,
                        },
                    ),
                });
            }
            if let Some(owner_tables) = elaboration.tables.machines.get_mut(entry_id) {
                owner_tables.applied_operations.extend(applied_ops);
            }
            // Populate machine envelopes and static_reach_parameters so Stage 06
            // admits silent callback termination premises on open templates.
            let mut envelopes = Vec::with_capacity(elaboration.module.machines.len());
            for machine in &elaboration.module.machines {
                let termination = if machine.contract.termination
                    == semantic_vocabulary::Termination::Terminates
                {
                    terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    }
                } else {
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                };
                envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
                    machine: machine.id,
                    envelope: terminal_psi::TerminalCallableEnvelope {
                        service_reach: machine.published_service_ceiling.clone(),
                        invocations: machine
                            .published_synchronous_entries
                            .iter()
                            .copied()
                            .map(terminal_psi::TerminalCallableInvocation::Service)
                            .collect(),
                        suspends: machine.published_may_suspend,
                        blocks: machine.published_may_block,
                        termination,
                    },
                }));
            }
            elaboration.module.execution.callables.machine_envelopes = envelopes;

            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(owner_names);
            for (_, binder_name, _) in &requirement_sigs {
                names.push(terminal_check_tables::names::MachineNames {
                    machine: binder_name.clone(),
                    state: String::from("entry"),
                    ..Default::default()
                });
            }
            elaboration.names = names;
            elaboration.callback_bound_violations = context.callback_bound_violations.clone();
            elaboration.boundary_display_names = context.boundary_display_names.clone();
            elaboration
                .boundary_display_names
                .sort_unstable_by_key(|(id, _)| *id);

            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(owner_symbol),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1e. Open generic declaration checks for finite structural `const` parameters
    // (`machine choose<const Plan: Storage>() -> u32 ensures ...`) so checking one closed
    // specialization never discharges the generic body across all cases of `Storage`, and
    // for boundary-trait provider members with callback binders so a provider cannot call
    // its worker outside the trait's public callback contract.
    {
        let entry_id = MachineId::new(1).expect("nonzero machine id");
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let has_ensures = input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
                .iter()
                .chain(
                    input
                        .syntax
                        .items
                        .capability_contracts(entry_state.contracts)
                        .iter(),
                )
                .any(|c| matches!(c.kind, CapabilityContractKind::Ensures));
            if !has_ensures {
                continue;
            }
            let type_params = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters);
            if type_params.is_empty()
                || !type_params
                    .iter()
                    .all(|tp| matches!(tp.kind, TypeParameterKind::Const { .. }))
            {
                continue;
            }
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            for &root_h in root_items {
                if let Some(sym) = input.resolved.item_symbol(input.dense_index, root_h) {
                    context.bind_symbol_item(sym.raw(), root_h);
                }
            }
            let mut enum_const_params: Vec<(Option<u32>, String, ValueType)> = Vec::new();
            let mut all_finite_enums = true;
            for tp in type_params {
                let TypeParameterKind::Const { type_reference } = tp.kind else {
                    all_finite_enums = false;
                    break;
                };
                let Some(ty_id) = context.type_reference_type(type_reference) else {
                    all_finite_enums = false;
                    break;
                };
                let Some(row) = input.typed.type_pool.row(ty_id) else {
                    all_finite_enums = false;
                    break;
                };
                if row.kind != typed_trees::TypeKind::Data {
                    all_finite_enums = false;
                    break;
                }
                let is_nullary_sum = context.item_for_symbol(row.data_first).is_some_and(|h| {
                    matches!(input.syntax.items.item(h), Item::Data(data)
                    if data.type_parameters.is_empty() && {
                        let members = input.syntax.items.data_members(data.members);
                        !members.is_empty()
                            && members.iter().all(|m| {
                                matches!(
                                    m,
                                    syntax_trees::item::DataMember::Variant(v)
                                        if v.payload.is_empty()
                                )
                            })
                    })
                });
                if !is_nullary_sum {
                    all_finite_enums = false;
                    break;
                }
                let Ok(Some(val_ty)) =
                    context.lower_type_for_reference(entry_id, type_reference, ty_id, &[])
                else {
                    all_finite_enums = false;
                    break;
                };
                let sym = input
                    .resolved
                    .parameter_symbol(tp.name.source_span())
                    .map(SymbolId::raw);
                enum_const_params.push((sym, tp.name.as_str(input.syntax).to_owned(), val_ty));
            }
            if !all_finite_enums || enum_const_params.is_empty() {
                continue;
            }
            let mut parameters = Vec::new();
            let mut formal_names = Vec::new();
            let mut params_ok = true;
            for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                let param = input.syntax.items.state_parameter(param_handle);
                let Some(param_ty) =
                    context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(entry_id, param.type_reference, ty, &[])
                                .ok()
                                .flatten()
                        })
                else {
                    params_ok = false;
                    break;
                };
                parameters.push(param_ty);
                formal_names.push(param.name.as_str(input.syntax).to_owned());
            }
            if !params_ok {
                continue;
            }
            let mut extra_formals = Vec::with_capacity(enum_const_params.len());
            for (sym, name, val_ty) in enum_const_params {
                parameters.push(val_ty);
                formal_names.push(name.clone());
                extra_formals.push((sym, name));
            }
            let result_type = if entry_state.return_type.is_valid() {
                let Ok(ret) = context
                    .type_reference_type(entry_state.return_type)
                    .map(|ty| {
                        context.lower_type_for_reference(entry_id, entry_state.return_type, ty, &[])
                    })
                    .transpose()
                else {
                    continue;
                };
                ret.flatten()
            } else {
                None
            };
            let mut signature = Signature::unread();
            signature.parameters = parameters;
            signature.result = result_type;
            let _ = contracts::lower_machine_contracts(
                &mut context,
                entry_id,
                None,
                &[],
                machine_def,
                Some(&entry_state),
                &mut signature,
            );
            // Only emit when at least one contract clause lowered onto `signature`.
            let dummy_spec = vec![typed_trees::TypeId::U32.raw(); type_params.len()];
            if signature.ensures.is_empty() {
                let _ = contracts::lower_machine_contracts(
                    &mut context,
                    entry_id,
                    None,
                    &dummy_spec,
                    machine_def,
                    Some(&entry_state),
                    &mut signature,
                );
            }
            if signature.ensures.is_empty() {
                continue;
            }
            let mut signatures = IdTable::default();
            signatures.push(signature);
            let Ok(body) = bodies::lower_open_generic_layout_body_with_formals(
                &mut context,
                &signatures,
                entry_id,
                context::MachineSource::Item(handle),
                &entry_state,
                &[],
                &extra_formals,
                Vec::new(),
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(body);
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                Some(entry_id),
                &mut [],
                &[],
                &check_bodies,
                &signatures,
                &[],
                &context.records,
                &context.callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &context.nominal,
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration).is_err() {
                continue;
            }
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: formal_names,
                ..Default::default()
            });
            elaboration.names = names;
            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }

        // Open check for boundary-trait provider conformance members whose trait requirement
        // declares a callback binder with authored contracts (`requires` / `ensures`): check the
        // provider member's body using the trait's public callback contract so a provider cannot
        // weaken its binder and call the worker outside the public contract.
        for (idx, &conf_handle) in root_items.iter().enumerate() {
            let Item::Conformance(conformance) = input.syntax.items.item(conf_handle) else {
                continue;
            };
            let conf_source = conformance
                .alias
                .as_ref()
                .unwrap_or(&conformance.trait_name)
                .source_span()
                .source_id;
            if !is_primary_source(conf_source) {
                continue;
            }
            let Some(conf_sym) = input.resolved.item_symbol(input.dense_index, conf_handle) else {
                continue;
            };
            let Some(trait_sym) = input.resolved.conformance_trait(conf_sym) else {
                continue;
            };
            let Some(trait_def) = root_items.iter().find_map(|&item| {
                if input.resolved.item_symbol(input.dense_index, item) != Some(trait_sym) {
                    return None;
                }
                match input.syntax.items.item(item) {
                    Item::Trait(trait_def) if trait_def.is_boundary => Some(trait_def),
                    _ => None,
                }
            }) else {
                continue;
            };
            let trait_sigs = input.syntax.items.state_signatures(trait_def.machines);
            for (member_index, member) in input
                .syntax
                .items
                .conformance_members(conformance.members)
                .iter()
                .enumerate()
            {
                let syntax_trees::item::ConformanceMember::Machine(member_machine) = member else {
                    continue;
                };
                let member_name = member_machine.name.as_str(input.syntax);
                let Some(&trait_sig_handle) = trait_sigs.iter().find(|&&sig_h| {
                    input
                        .syntax
                        .items
                        .state_signature(sig_h)
                        .name
                        .as_str(input.syntax)
                        == member_name
                }) else {
                    continue;
                };
                let trait_sig = input.syntax.items.state_signature(trait_sig_handle);
                let trait_tparams = input
                    .syntax
                    .items
                    .type_parameters(trait_sig.type_parameters);
                let member_tparams = input
                    .syntax
                    .items
                    .type_parameters(member_machine.type_parameters);
                if trait_tparams.len() != member_tparams.len() || trait_tparams.is_empty() {
                    continue;
                }
                let state_handles = input.syntax.items.state_handles(member_machine.states);
                if state_handles.len() != 1 {
                    continue;
                }
                let entry_state = input.syntax.items.state(state_handles[0]).clone();
                let mut context = SideTableContext::new(
                    input.syntax,
                    input.dense_index,
                    input.resolved,
                    input.typed,
                    input.prepared,
                );
                context.target = target;
                context.active_type_parameters = Some(member_machine.type_parameters);
                for &root_h in root_items {
                    if let Some(sym) = input.resolved.item_symbol(input.dense_index, root_h) {
                        context.bind_symbol_item(sym.raw(), root_h);
                    }
                }
                let spec_args: Vec<u32> = member_tparams
                    .iter()
                    .map(|tp| match tp.kind {
                        TypeParameterKind::Type => typed_trees::TypeId::U32.raw(),
                        _ => typed_trees::TypeId::U32.raw(),
                    })
                    .collect();
                let mut callback_formals: Vec<(Option<u32>, String, ValueType)> = Vec::new();
                for (trait_tp, member_tp) in trait_tparams.iter().zip(member_tparams.iter()) {
                    let TypeParameterKind::Const {
                        type_reference: trait_cb_ref,
                    } = trait_tp.kind
                    else {
                        continue;
                    };
                    let cb_sig_handle =
                        match input.syntax.type_references.type_reference(trait_cb_ref) {
                            TypeReferenceNode::Callable { signature } => Some(*signature),
                            TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => {
                                input
                                    .resolved
                                    .type_symbol(input.dense_index, trait_cb_ref)
                                    .and_then(|sym| context.item_for_symbol(sym.raw()))
                                    .and_then(|item| match input.syntax.items.item(item) {
                                        Item::TypeAlias(alias) => {
                                            let exp = if alias.expansion.is_valid() {
                                                alias.expansion
                                            } else {
                                                alias.authored_expansion
                                            };
                                            match input.syntax.type_references.type_reference(exp) {
                                                TypeReferenceNode::Callable { signature } => {
                                                    Some(*signature)
                                                }
                                                _ => None,
                                            }
                                        }
                                        _ => None,
                                    })
                            }
                            _ => None,
                        };
                    let Some(sig_handle) = cb_sig_handle else {
                        continue;
                    };
                    if input
                        .syntax
                        .items
                        .state_signature(sig_handle)
                        .contracts
                        .is_empty()
                    {
                        continue;
                    }
                    let lowered_from_ref = context
                        .type_reference_type(trait_cb_ref)
                        .and_then(|cb_ty_id| {
                            context
                                .lower_type_for_reference(
                                    entry_id,
                                    trait_cb_ref,
                                    cb_ty_id,
                                    &spec_args,
                                )
                                .ok()
                                .flatten()
                        })
                        .filter(|val_ty| match val_ty {
                            ValueType::Scalar(ScalarType::Callable(contract_id), _) => context
                                .callables
                                .contracts
                                .get(*contract_id)
                                .is_some_and(|contract| !contract.signature.requires.is_empty()),
                            _ => false,
                        });
                    let cb_val_ty = if let Some(val_ty) = lowered_from_ref {
                        val_ty
                    } else {
                        let state_sig = input.syntax.items.state_signature(sig_handle);
                        let mut cb_params = Vec::new();
                        let mut cb_ok = true;
                        for &param_handle in
                            input.syntax.items.state_parameters(state_sig.parameters)
                        {
                            let param = input.syntax.items.state_parameter(param_handle);
                            if param.relevance == language_core::BindingRelevance::Erased {
                                continue;
                            }
                            let param_ty = context
                                .type_reference_type(param.type_reference)
                                .and_then(|ty| {
                                    context
                                        .lower_type_for_reference(
                                            entry_id,
                                            param.type_reference,
                                            ty,
                                            &spec_args,
                                        )
                                        .ok()
                                        .flatten()
                                })
                                .or_else(|| {
                                    context
                                        .lower_type(entry_id, typed_trees::TypeId::U32, &spec_args)
                                        .ok()
                                        .flatten()
                                });
                            if let Some(vt) = param_ty {
                                cb_params.push(vt);
                            } else {
                                cb_ok = false;
                                break;
                            }
                        }
                        if !cb_ok {
                            continue;
                        }
                        let cb_result = if state_sig.return_type.is_valid() {
                            context
                                .type_reference_type(state_sig.return_type)
                                .and_then(|ty| {
                                    context
                                        .lower_type_for_reference(
                                            entry_id,
                                            state_sig.return_type,
                                            ty,
                                            &spec_args,
                                        )
                                        .ok()
                                        .flatten()
                                })
                                .or_else(|| {
                                    context
                                        .lower_type(entry_id, typed_trees::TypeId::U32, &spec_args)
                                        .ok()
                                        .flatten()
                                })
                        } else {
                            None
                        };
                        let mut contract_sig = Signature::unread();
                        contract_sig.parameters = cb_params;
                        contract_sig.result = cb_result;
                        contract_sig.operational.suspension = Some(false);
                        contract_sig.operational.blocking = Some(false);
                        contract_sig.crashes = crate::body::CrashCeiling::Authored(Vec::new());
                        contract_sig.reaches = crate::body::Ceiling::Authored(Vec::new());
                        contract_sig.invokes = crate::body::Ceiling::Authored(Vec::new());
                        contract_sig.termination = crate::body::Termination::Promised;
                        let Ok(requires_origins) = contracts::lower_state_signature_contracts(
                            &mut context,
                            entry_id,
                            &spec_args,
                            sig_handle,
                            &mut contract_sig,
                            None,
                        ) else {
                            continue;
                        };
                        if contract_sig.requires.is_empty() {
                            continue;
                        }
                        let contract_id = context.intern_callable_contract(
                            format!("trait_cb#{idx}_{member_index}"),
                            contract_sig,
                            requires_origins,
                            Vec::new(),
                        );
                        context
                            .contract_signatures
                            .insert(contract_id.get(), sig_handle);
                        ValueType::plain(ScalarType::Callable(contract_id))
                    };
                    let member_sym = input
                        .resolved
                        .parameter_symbol(member_tp.name.source_span())
                        .map(SymbolId::raw);
                    callback_formals.push((
                        member_sym,
                        member_tp.name.as_str(input.syntax).to_owned(),
                        cb_val_ty,
                    ));
                }
                if callback_formals.is_empty() {
                    continue;
                }
                let mut parameters = Vec::new();
                let mut formal_names = Vec::new();
                let mut params_ok = true;
                for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                    let param = input.syntax.items.state_parameter(param_handle);
                    let Some(param_ty) = context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(
                                    entry_id,
                                    param.type_reference,
                                    ty,
                                    &spec_args,
                                )
                                .ok()
                                .flatten()
                        })
                    else {
                        params_ok = false;
                        break;
                    };
                    parameters.push(param_ty);
                    formal_names.push(param.name.as_str(input.syntax).to_owned());
                }
                if !params_ok {
                    continue;
                }
                let base_param_count = parameters.len();
                let mut extra_formals = Vec::with_capacity(callback_formals.len());
                for (sym, name, val_ty) in callback_formals {
                    parameters.push(val_ty);
                    formal_names.push(name.clone());
                    extra_formals.push((sym, name));
                }
                let callback_invocations: Vec<terminal_psi::TerminalCallableInvocation> =
                    (base_param_count..parameters.len())
                        .map(|param_index| {
                            terminal_psi::TerminalCallableInvocation::Parameter(param_index as u32)
                        })
                        .collect();
                let result_type = if entry_state.return_type.is_valid() {
                    let Ok(ret) = context
                        .type_reference_type(entry_state.return_type)
                        .map(|ty| {
                            context.lower_type_for_reference(
                                entry_id,
                                entry_state.return_type,
                                ty,
                                &spec_args,
                            )
                        })
                        .transpose()
                    else {
                        continue;
                    };
                    ret.flatten()
                } else {
                    None
                };
                let mut signature = Signature::unread();
                signature.parameters = parameters;
                signature.result = result_type;
                signature.operational.suspension = Some(false);
                signature.operational.blocking = Some(false);
                signature.crashes = crate::body::CrashCeiling::Authored(Vec::new());
                signature.reaches = crate::body::Ceiling::Authored(Vec::new());
                signature.invokes = crate::body::Ceiling::Inferred;
                signature.termination = crate::body::Termination::Promised;
                let mut contract_spec_args = Vec::with_capacity(
                    input
                        .syntax
                        .items
                        .type_parameters(conformance.type_parameters)
                        .len()
                        + spec_args.len(),
                );
                for conf_tp in input
                    .syntax
                    .items
                    .type_parameters(conformance.type_parameters)
                {
                    let _ = conf_tp;
                    contract_spec_args.push(typed_trees::TypeId::U32.raw());
                }
                contract_spec_args.extend_from_slice(&spec_args);
                if contracts::lower_machine_contracts(
                    &mut context,
                    entry_id,
                    Some(conf_handle),
                    &contract_spec_args,
                    member_machine,
                    Some(&entry_state),
                    &mut signature,
                )
                .is_err()
                {
                    continue;
                }
                let mut signatures = IdTable::default();
                signatures.push(signature);
                let Ok(body) = bodies::lower_open_generic_layout_body_with_formals(
                    &mut context,
                    &signatures,
                    entry_id,
                    context::MachineSource::ConformanceMember {
                        conformance_item: conf_handle,
                        member_index,
                    },
                    &entry_state,
                    &spec_args,
                    &extra_formals,
                    Vec::new(),
                ) else {
                    continue;
                };
                let mut check_bodies = IdTable::default();
                check_bodies.push(body);
                let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
                let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
                let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                    Some(entry_id),
                    &mut [],
                    &[],
                    &check_bodies,
                    &signatures,
                    &[],
                    &context.records,
                    &context.callables,
                    &empty_boundaries,
                    &empty_field_openings,
                    &[],
                    &context.nominal,
                    &[],
                    &[],
                    &[],
                    terminal_codec::TerminalPublication::Portable,
                ) else {
                    continue;
                };
                if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration)
                    .is_err()
                {
                    continue;
                }
                attach_single_form_declaration_and_envelope(
                    &mut elaboration,
                    entry_id,
                    member_name,
                    "entry",
                );
                // The synthetic open-check form materializes static callback
                // binders as trailing parameters, so allow invoking only those
                // callback parameters in this synthetic envelope.
                if let Some(Some(machine_envelope)) = elaboration
                    .module
                    .execution
                    .callables
                    .machine_envelopes
                    .first_mut()
                {
                    machine_envelope.envelope.invocations = callback_invocations;
                }
                let mut names = terminal_check_tables::CheckingRows::default();
                names.push(terminal_check_tables::names::MachineNames {
                    machine: member_name.to_owned(),
                    declared: Some(member_machine.name.source_span()),
                    state: String::from("entry"),
                    formals: formal_names,
                    ..Default::default()
                });
                elaboration.names = names;
                forms.push(terminal_check_tables::compilation::GenericForms {
                    template: symbols::SymbolHandle::from_arena_index(
                        conf_sym.raw().wrapping_add(idx as u32 + 1),
                    ),
                    name: member_name.to_owned(),
                    forms: Ok(vec![elaboration]),
                    applies: Some(Vec::new()),
                });
            }
        }
    }

    // 2. Primary-file `Item::Const` standing `data requires` checks.
    if has_primary_const && has_data_with_requires {
        let mut context = SideTableContext::new(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
        );
        context.target = target;
        if lower_declarations_and_signatures(
            &mut context,
            input.entry_specialization,
            &[],
            &[],
            &[],
            &[],
            true,
        )
        .is_ok()
        {
            fn record_has_standing_requires(
                records: &IdTable<StructuralTypeId, RecordType>,
                record_id: StructuralTypeId,
                visited: &mut Vec<StructuralTypeId>,
            ) -> bool {
                if visited.contains(&record_id) {
                    return false;
                }
                visited.push(record_id);
                let Some(record) = records.get(record_id) else {
                    return false;
                };
                if !record.requires.is_empty() {
                    return true;
                }
                match &record.shape {
                    StorageShape::Record(fields) => fields.iter().any(|field| {
                        matches!(field.value_type, ValueType::Record(child, _, _) if record_has_standing_requires(records, child, visited))
                    }),
                    StorageShape::FixedArray { element, .. } => {
                        record_has_standing_requires(records, *element, visited)
                    }
                    StorageShape::Sum(cases) => cases.iter().any(|case| {
                        case.fields.iter().any(|field| {
                            matches!(field.value_type, ValueType::Record(child, _, _) if record_has_standing_requires(records, child, visited))
                        })
                    }),
                    _ => false,
                }
            }

            let const_items: Vec<(usize, syntax_trees::item::ItemHandle)> = root_items
                .iter()
                .enumerate()
                .filter_map(|(idx, &handle)| match input.syntax.items.item(handle) {
                    Item::Const(const_def)
                        if is_primary_source(const_def.name.source_span().source_id) =>
                    {
                        Some((idx, handle))
                    }
                    _ => None,
                })
                .collect();

            for (idx, handle) in const_items {
                let Item::Const(const_def) = input.syntax.items.item(handle) else {
                    continue;
                };
                let value_expr = const_def.value();
                if !value_expr.is_valid() {
                    continue;
                }
                let const_type = context
                    .type_reference_type(const_def.type_reference)
                    .and_then(|ty| context.lower_type(entry_id, ty, &[]).ok().flatten())
                    .or_else(|| {
                        context
                            .effective_expression_type(None, value_expr)
                            .and_then(|ty| context.lower_type(entry_id, ty, &[]).ok().flatten())
                    });
                let Some(const_value_type) = const_type else {
                    continue;
                };
                let ValueType::Record(record_id, _, _) = const_value_type else {
                    continue;
                };
                let mut visited = Vec::new();
                if !record_has_standing_requires(&context.records, record_id, &mut visited) {
                    continue;
                }

                let mut signatures = IdTable::default();
                let mut const_sig = Signature::unread();
                const_sig.result = Some(const_value_type);
                signatures.push(const_sig);
                let Ok(body) = bodies::lower_const_initializer_body(
                    &mut context,
                    &signatures,
                    entry_id,
                    handle,
                    value_expr,
                    const_value_type,
                ) else {
                    continue;
                };
                let mut check_bodies = IdTable::default();
                check_bodies.push(body);
                let empty_callables = crate::callables::CallableNamespace::default();
                let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
                let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
                let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                    Some(entry_id),
                    &mut [],
                    &[],
                    &check_bodies,
                    &signatures,
                    &[],
                    &context.records,
                    &empty_callables,
                    &empty_boundaries,
                    &empty_field_openings,
                    &[],
                    &context.nominal,
                    &[],
                    &[],
                    &[],
                    terminal_codec::TerminalPublication::Portable,
                ) else {
                    continue;
                };
                if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration)
                    .is_err()
                {
                    continue;
                }
                attach_single_form_declaration_and_envelope(
                    &mut elaboration,
                    entry_id,
                    const_def.name.as_str(input.syntax),
                    "const",
                );
                let machine_names = terminal_check_tables::names::MachineNames {
                    machine: const_def.name.as_str(input.syntax).to_owned(),
                    declared: Some(const_def.name.source_span()),
                    state: String::from("const"),
                    ..Default::default()
                };
                let mut names = terminal_check_tables::CheckingRows::default();
                names.push(machine_names);
                elaboration.names = names;
                for (machine_id, calls) in &context.clause_calls {
                    if let Some(machine) = elaboration
                        .module
                        .machines
                        .iter()
                        .find(|machine| machine.id == *machine_id)
                    {
                        elaboration.clause_applications.push(
                            terminal_check_tables::program::ClauseApplications {
                                diagnostic: *machine_id,
                                inputs: machine.parameters.clone(),
                                places: machine.structural_parameters.clone(),
                                result: machine.result.clone(),
                                calls: calls.clone(),
                            },
                        );
                    }
                }
                elaboration.callback_bound_violations = context.callback_bound_violations.clone();
                elaboration.boundary_display_names = context.boundary_display_names.clone();
                elaboration
                    .boundary_display_names
                    .sort_unstable_by_key(|(id, _)| *id);

                let symbol_idx = input
                    .resolved
                    .item_symbol(input.dense_index, handle)
                    .map_or(idx as u32 + 1, |s| s.raw());
                forms.push(terminal_check_tables::compilation::GenericForms {
                    template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                    name: const_def.name.as_str(input.syntax).to_owned(),
                    forms: Ok(vec![elaboration]),
                    applies: Some(Vec::new()),
                });
            }
        }
    }

    Ok(forms)
}
