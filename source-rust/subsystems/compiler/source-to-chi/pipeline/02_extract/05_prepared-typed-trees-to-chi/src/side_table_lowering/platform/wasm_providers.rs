// Resolve sealed WebAssembly members against their bundled declarations.
// Lower the bodyless implementation independently of the required header so
// Stage 06 can check both contracts before publishing the external supply.
use super::{PreparedProviderSelection, SideTableContext, native_services};
use crate::Unserved;
use language_core::bundled_files::BundledFile;
use language_core::sealed_intrinsics::{SealedIntrinsic, SealedIntrinsicCatalog, WasmOperation};
use semantic_vocabulary::MachineId;
use syntax_trees::item::{ConformanceMember, Item};
use terminal_check_tables::Checked;

pub(super) use chi_internal::handoff::WasmProviderMember as Member;

pub(super) fn lower_members(
    context: &mut SideTableContext<'_>,
    entry: MachineId,
    selections: &[PreparedProviderSelection],
) -> Checked<Vec<Member>> {
    let mut rows: Vec<Member> = Vec::new();
    let Some(files) = context.sources else {
        return Ok(rows);
    };
    let syntax = context.syntax;
    let invalid = || {
        Unserved::Declaration("sealed WebAssembly provider lost its matching Core declaration")
            .at_machine(entry)
    };
    for (selection_index, selection) in selections.iter().enumerate() {
        if !selection.selected || !WasmOperation::is_wasm_target(&selection.target_name) {
            continue;
        }
        let Some(handle) = context.item_for_symbol(selection.conformance_symbol_id) else {
            continue;
        };
        let Item::Conformance(provider) = syntax.items.item(handle) else {
            continue;
        };
        if files.bundled_core_file(provider.trait_name.source_span().source_id)
            != Some(BundledFile::CoreWasmPrimitives)
        {
            continue;
        }
        for (method_index, method) in selection.methods.iter().enumerate() {
            let Some(required) = context
                .lowered_requirements
                .iter()
                .find(|row| row.requirement == method.requirement)
                .map(|row| row.boundary)
            else {
                continue;
            };
            let member_path = format!("{}::{}", selection.provider_name, method.requirement_name);
            let classify = |name| {
                SealedIntrinsicCatalog::classify_bundled(BundledFile::CoreWasmPrimitives, name)
            };
            let (
                Some(SealedIntrinsic::WasmRequirement(operation)),
                Some(SealedIntrinsic::WasmRealization(actual)),
            ) = (classify(&method.requirement_name), classify(&member_path))
            else {
                return Err(invalid());
            };
            let trait_handle = context
                .item_for_symbol(method.requirement.owner_symbol)
                .ok_or_else(invalid)?;
            let Item::Trait(definition) = syntax.items.item(trait_handle) else {
                return Err(invalid());
            };
            if actual != operation
                || files.bundled_core_file(definition.name.source_span().source_id)
                    != Some(BundledFile::CoreWasmPrimitives)
            {
                return Err(invalid());
            }
            let (ordinal, machine) = syntax
                .items
                .conformance_members(provider.members)
                .iter()
                .enumerate()
                .find_map(|(ordinal, member)| {
                    let ConformanceMember::Machine(machine) = member else {
                        return None;
                    };
                    (machine.boundary && machine.name.as_str(syntax) == method.method_name.as_ref())
                        .then_some((ordinal, machine))
                })
                .ok_or_else(invalid)?;
            let symbol = context
                .resolved
                .conformance_member_symbol(selection.conformance_symbol_id, ordinal)
                .ok_or_else(invalid)?
                .raw();
            let implementation = if let Some(existing) =
                rows.iter().find(|row| row.symbol == symbol)
            {
                existing.implementation
            } else {
                let state = syntax
                    .items
                    .state_handles(machine.states)
                    .first()
                    .map(|&handle| syntax.items.state(handle));
                let signature = super::declarations::lower_machine_signature(
                    context,
                    super::declarations::MachineSignatureRequest::new(
                        entry, symbol, machine, state,
                    ),
                )?;
                let state = state.ok_or_else(invalid)?;
                let (parameters, result) =
                    native_services::declared_types(syntax, state.parameters, state.return_type)
                        .map_err(|_| invalid())?;
                let boundary = context.allocate_boundary(
                    &member_path,
                    signature,
                    crate::declare::boundary_sources::BoundaryOrigin::Authored(
                        machine.name.source_span(),
                    ),
                );
                let supplied = context
                    .boundaries
                    .rows
                    .get_mut(boundary)
                    .ok_or_else(invalid)?;
                if machine.terminates_guarantee {
                    supplied.envelope.termination =
                        terminal_psi::TerminalCallableTermination::Terminates {
                            premises: Vec::new(),
                        };
                }
                supplied
                    .declaration
                    .set_declared_types(parameters, result.unwrap_or_else(|| "unit".to_owned()));
                boundary
            };
            rows.push(Member {
                requirement: required,
                implementation,
                operation,
                symbol,
                selection: selection_index,
                method: method_index,
                member: std::sync::Arc::from(member_path),
            });
        }
    }
    Ok(rows)
}
