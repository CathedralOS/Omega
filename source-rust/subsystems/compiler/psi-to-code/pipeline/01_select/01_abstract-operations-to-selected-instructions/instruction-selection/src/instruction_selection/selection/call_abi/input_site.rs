// Locates unique invocation sites, installation/cleanup/no-normal calls, and
// same-block producer ordering cuts in a legalized function.

use legalized_operations::LegalizedScalarTerminator;
use semantic_vocabulary::{BlockId, InvocationSite, OperationId};

pub(crate) fn installation_call<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    operation: OperationId,
    role: target_vocabulary::InstallationCallRole,
) -> Option<&'input legalized_operations::LegalizedScalarCall> {
    let mut rows = source
        .instructions()
        .filter(|row| row.operation == operation);
    let row = rows.next()?;
    if rows.next().is_some() {
        return None;
    }
    let legalized_operations::LegalizedScalarInstructionKind::InstallStaticInterrupt {
        calls, ..
    } = row.structural()?
    else {
        return None;
    };
    Some(
        &calls[match role {
            target_vocabulary::InstallationCallRole::Validate => 0,
            target_vocabulary::InstallationCallRole::Work => 1,
        }],
    )
}

pub(crate) fn use_cut(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    site: InvocationSite,
) -> Option<(BlockId, usize)> {
    let mut found = None;
    for block in &source.blocks {
        match site {
            InvocationSite::Operation(operation) => {
                for (position, row) in block.instructions.iter().enumerate() {
                    if row.operation == operation && found.replace((block.id, position)).is_some() {
                        return None;
                    }
                }
            }
            InvocationSite::InvokeNoNormal(edge) => {
                if matches!(&block.terminator,
                    LegalizedScalarTerminator::InvokeNoNormal { psi_edge, .. } if *psi_edge == edge)
                    && found
                        .replace((block.id, block.instructions.len()))
                        .is_some()
                {
                    return None;
                }
            }
            InvocationSite::Cleanup {
                edge,
                action_ordinal,
            } => {
                // This cut locates static storage and preceding producers;
                // it is not a pre-action content or authority snapshot.
                // Runtime argument copies execute in exact roster order.
                let owner = target_vocabulary::CallSiteOwner::CleanupAction {
                    edge,
                    action_ordinal,
                };
                for (actual, _) in block.terminator.cleanup_calls() {
                    if *actual == owner
                        && found
                            .replace((block.id, block.instructions.len()))
                            .is_some()
                    {
                        return None;
                    }
                }
            }
            InvocationSite::ExternalCompletion(edge) => {
                if matches!(&block.terminator,
                    LegalizedScalarTerminator::ExternalCompletion { psi_edge, .. } if *psi_edge == edge)
                    && found
                        .replace((block.id, block.instructions.len()))
                        .is_some()
                {
                    return None;
                }
            }
        }
    }
    found
}

pub(crate) fn cleanup_call<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    site: InvocationSite,
) -> Option<&'input legalized_operations::LegalizedScalarCall> {
    let InvocationSite::Cleanup {
        edge,
        action_ordinal,
    } = site
    else {
        return None;
    };
    let owner = target_vocabulary::CallSiteOwner::CleanupAction {
        edge,
        action_ordinal,
    };
    let mut found = None;
    for block in &source.blocks {
        for (actual, call) in block.terminator.cleanup_calls() {
            if *actual == owner && found.replace(call).is_some() {
                return None;
            }
        }
    }
    found
}

pub(crate) fn producer_before_cut<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    producer: OperationId,
    used: (BlockId, usize),
) -> Option<(
    BlockId,
    usize,
    legalized_operations::native_geometry::NativeRow<'input>,
)> {
    let mut producers = source.blocks.iter().flat_map(|block| {
        block
            .instructions
            .iter()
            .enumerate()
            .filter(move |(_, row)| row.operation == producer)
            .map(move |(position, row)| (block.id, position, row))
    });
    let produced = producers.next()?;
    // Reject duplicate producer operations and require a same-block producer
    // to strictly precede the use cut so a call cannot read its own output.
    if producers.next().is_some() || produced.0 == used.0 && produced.1 >= used.1 {
        return None;
    }
    Some(produced)
}

pub(crate) fn producer_before_use<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    producer: OperationId,
    site: InvocationSite,
) -> Option<(
    BlockId,
    usize,
    legalized_operations::native_geometry::NativeRow<'input>,
)> {
    let used = use_cut(source, site)?;
    producer_before_cut(source, producer, used)
}

pub(crate) fn no_normal_result<'source>(
    source: &'source crate::instruction_selection::native_geometry::NativeFunction<'source>,
    site: InvocationSite,
    call: &legalized_operations::LegalizedScalarCall,
) -> Option<&'source operation_operands::values::AbstractFunctionResult> {
    let InvocationSite::InvokeNoNormal(edge) = site else {
        return None;
    };
    let mut found = None;
    for block in &source.blocks {
        if let LegalizedScalarTerminator::InvokeNoNormal {
            psi_edge,
            call: retained,
            declared_result,
            ..
        } = &block.terminator
            && *psi_edge == edge
            && found
                .replace((retained.as_ref(), declared_result))
                .is_some()
        {
            return None;
        }
    }
    found.and_then(|(retained, declared_result)| (retained == call).then_some(declared_result))
}
#[cfg(test)]
mod cleanup_tests;
