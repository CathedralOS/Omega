// Emits the ordinary `Validate` (returning Boolean) and no-normal `Work` helper calls
// embedded inside `InstallStaticInterrupt`.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, VirtualRegisterId,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use legalized_operations::LegalizedScalarCall;
use target_vocabulary::{CallSiteOwner, InstallationCallRole};

struct Invocation<'a> {
    row: &'a EmissionRow<'a>, // Enclosing `InstallStaticInterrupt` instruction owning the call site.
    call: &'a LegalizedScalarCall, // Admitted helper call (`Validate` or `Work`) being marshaled.
}
impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource
    for Invocation<'_>
{
    fn invocation_site(&self) -> semantic_vocabulary::InvocationSite {
        semantic_vocabulary::InvocationSite::Operation(self.row.operation)
    }
    fn invocation_call_plan(&self) -> Option<&calling_conventions::CallPlan> {
        Some(&self.call.call_plan)
    }
    fn invocation_ownership(&self) -> &[operation_evidence::provenance::OwnershipEvent] {
        &[]
    }
    fn invocation_work(&self) -> &[operation_evidence::provenance::WorkSettlement] {
        &[]
    }
    fn invocation_argument_place(
        &self,
        position: usize,
    ) -> Option<semantic_vocabulary::PlaceId> {
        match self.call.arguments.get(position)? {
            legalized_operations::LegalizedScalarArgument::Structural { semantic, .. } => {
                Some(semantic.place)
            }
            _ => None,
        }
    }
}

pub(crate) fn emit(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    role: InstallationCallRole,
    call: &LegalizedScalarCall,
    builder: &mut Builder<'_>,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let invalid = || {
        SelectedInstructionError::custody_because("installed helper lost its checked ordinary call")
    };
    let owner = CallSiteOwner::Installation {
        operation: row.operation,
        role,
    };
    let environment = builder.environment;
    let key = match role {
        InstallationCallRole::Validate => {
            crate::instruction_selection::selection::scalar_call_abi::unit_key_indexed(
                call,
                environment,
                builder.call_key_index,
            )
        }
        InstallationCallRole::Work => {
            crate::instruction_selection::selection::scalar_call_abi::work_no_normal_key_indexed(
                call,
                environment,
                builder.call_key_index,
            )
        }
    }
    .ok_or_else(invalid)?;
    let constraint = crate::instruction_selection::selection::construction::scalar_graph::row(
        builder.catalog,
        key,
    )?;
    crate::instruction_selection::selection::scalar_call_abi::validate_with_resolved_key(
        function,
        source,
        call,
        crate::instruction_selection::selection::scalar_call_abi::ResolvedCallValidation {
            owner,
            key,
            row: constraint,
            environment,
            key_index: builder.call_key_index,
            call_tables: builder.call_tables,
            key_already_verified: true,
        },
    )?;
    let invocation = Invocation { row, call };
    let mut operands = crate::instruction_selection::selection::construction::scalar_graph::call_arguments::marshal(
        source,
        &invocation,
        call,
        builder,
        invalid,
    )?;
    let (kind, result) = match role {
        InstallationCallRole::Validate => {
            let output = constraint.operands.last().ok_or_else(invalid)?;
            let result = crate::instruction_selection::selection::construction::scalar_graph::no_normal::scratch(
                builder,
                output.class,
                semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                operands.len(),
            )?;
            operands.push(result);
            (
                selected_instructions::SelectedInstructionKind::CallScalar {
                    target: selected_instructions::SelectedCallTarget::from_native(call.target),
                },
                Some(result),
            )
        }
        InstallationCallRole::Work => {
            call.validate_no_normal_shape().map_err(|_| invalid())?;
            (
                selected_instructions::SelectedInstructionKind::InvokeNoNormal {
                    target: selected_instructions::SelectedCallTarget::from_native(call.target),
                },
                None,
            )
        }
    };
    crate::instruction_selection::selection::construction::scalar_graph::call_arguments::emit_call(
        builder,
        owner,
        std::sync::Arc::new(call.clone()),
        row.effect,
        Vec::new(),
        kind,
        key,
        &operands,
        crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(
            &invocation,
        ),
    )?;
    if role == InstallationCallRole::Work {
        crate::instruction_selection::selection::construction::scalar_graph::operation_control::finish_installation_work(builder, row)?;
    }
    Ok(result)
}
