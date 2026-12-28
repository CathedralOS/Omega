// Instruction selection for owned cleanup-action calls emitted on exit edges.

use super::super::{Builder, SelectedInstructionKind};
use crate::instruction_selection::SelectedInstructionError;
use legalized_operations::{LegalizedScalarArgument, LegalizedScalarCall};
use operation_evidence::provenance::EffectLink;
use semantic_vocabulary::InvocationSite;
use target_vocabulary::{CallSiteOwner, NativeCallOrigin};

pub(crate) fn emit(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    owner: CallSiteOwner,
    call: &LegalizedScalarCall,
    effect: EffectLink,
    builder: &mut Builder<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<(), SelectedInstructionError> {
    let CallSiteOwner::CleanupAction {
        edge,
        action_ordinal,
    } = owner
    else {
        return Err(SelectedInstructionError::custody());
    };
    let site = InvocationSite::Cleanup {
        edge,
        action_ordinal,
    };
    let [LegalizedScalarArgument::Structural { semantic, .. }] = call.arguments.as_ref() else {
        return Err(SelectedInstructionError::custody());
    };
    if call.source != NativeCallOrigin::Authored
        || semantic.access != terminal_psi::StructuralAccess::Owned
        || call.result_placement.is_some()
        || call.structural_result.is_some()
        || call
            .claim_transfers
            .iter()
            .any(|transfer| transfer.argument_index != 0)
        || !call.crash_continuations.is_empty()
        || crate::instruction_selection::selection::scalar_call_abi::input_site::cleanup_call(
            source, site,
        ) != Some(call)
    {
        return Err(SelectedInstructionError::custody());
    }
    // Each cleanup owns its own transfer, even when several calls run on
    // the same edge. The return instruction's events cover the return.
    let claims: Vec<_> = call.claim_transfers.iter().map(|row| row.claim).collect();
    let ownership = if claims.is_empty() {
        Vec::new()
    } else {
        vec![operation_evidence::provenance::OwnershipEvent::ClaimTransfer(claims)]
    };
    let invocation = super::super::call_arguments::TerminalInvocation {
        site,
        call,
        ownership: &ownership,
        work: &[],
    };
    let key = super::super::call_arguments::validated_call_key(
        function,
        source,
        call,
        owner,
        builder,
        environment,
        SelectedInstructionError::custody,
    )?;
    let operands = super::super::call_arguments::marshal(
        source,
        &invocation,
        call,
        builder,
        SelectedInstructionError::custody,
    )?;
    let provenance = super::super::call_arguments::invocation_provenance(&invocation);
    super::super::call_arguments::emit_call(
        builder,
        owner,
        std::sync::Arc::new(call.clone()),
        effect,
        ownership,
        SelectedInstructionKind::CallUnit {
            target: selected_instructions::SelectedCallTarget::from_native(call.target),
        },
        key,
        &operands,
        provenance,
    )?;
    Ok(())
}
