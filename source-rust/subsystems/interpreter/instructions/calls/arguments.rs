// We partition and prepare structural call arguments into owned scalar arrays
// and descriptor-backed carriers, rewriting opened package types on dispatch.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::custody::StructuralArgumentSources;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::runtime_rows::DensePlaceRows;
use crate::storage::scalar_array::ScalarArrayBindings;
use semantic_vocabulary::MachineId;
use terminal_psi::{StructuralAccess, StructuralArgument, StructuralParameterDeclaration};

pub(crate) struct StructuralCallArguments {
    pub(crate) local_identity_cursor: Option<u64>, // Snapshot cursor committed only once the call actually enters.
    pub(crate) descriptor_parameters: Option<Vec<StructuralParameterDeclaration>>, // `None` means all callee formals are in `values` (`scalar_arrays` is empty); `Some` holds the non-scalar-array subset.
    pub(crate) values: DensePlaceRows<TerminalStructuralValue>,
    pub(crate) aggregate_backings: DensePlaceRows<crate::storage::reference::AggregateBacking>,
    pub(crate) byte_sequences: DensePlaceRows<ByteSequenceBinding>,
    pub(crate) primitive_loans: DensePlaceRows<crate::storage::primitive_storage::PrimitiveLoan>,
    pub(crate) scalar_arrays: ScalarArrayBindings, // Owned scalar-array formals bypass descriptor staging.
    pub(crate) element_views: DensePlaceRows<crate::storage::element_views::ElementView>,
}

impl StructuralCallArguments {
    // Verify that `values` and `scalar_arrays` form an exact disjoint partition
    // of `parameters` and that `descriptor_parameters` preserves their order.
    pub(crate) fn validate_carrier_partition(
        &self,
        parameters: &[StructuralParameterDeclaration],
    ) -> Result<(), TerminalInterpretError> {
        if self.values.len() + self.scalar_arrays.len() != parameters.len() {
            return Err(malformed());
        }
        match &self.descriptor_parameters {
            None => {
                if !self.scalar_arrays.is_empty() {
                    return Err(malformed());
                }
                for parameter in parameters {
                    if !self.values.contains_key(&parameter.place) {
                        return Err(malformed());
                    }
                }
                Ok(())
            }
            Some(descriptor_parameters) => {
                if descriptor_parameters.len() != self.values.len() {
                    return Err(malformed());
                }
                let mut descriptors = descriptor_parameters.iter();
                for parameter in parameters {
                    let opaque = self.values.contains_key(&parameter.place);
                    let arrays = self.scalar_arrays.contains_key(&parameter.place);
                    if usize::from(opaque) + usize::from(arrays) != 1
                        || (opaque && descriptors.next() != Some(parameter))
                    {
                        return Err(malformed());
                    }
                }
                if descriptors.next().is_some() {
                    return Err(malformed());
                }
                Ok(())
            }
        }
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn prepare_structural_call_arguments(
        &self,
        callee: MachineId,
        arguments: &[StructuralArgument],
    ) -> Result<StructuralCallArguments, TerminalInterpretError> {
        self.prepare_structural_call_at(callee, arguments, None)
    }

    pub(crate) fn prepare_structural_call_at(
        &self,
        callee: MachineId,
        arguments: &[StructuralArgument],
        opened: Option<(
            &terminal_psi::Operation,
            &terminal_psi::TerminalCallableContract,
        )>,
    ) -> Result<StructuralCallArguments, TerminalInterpretError> {
        let machine = self.program.verified_machine(callee)?;
        if machine.structural_parameters.len() != arguments.len() {
            return Err(TerminalInterpretError::StructuralArgumentCount {
                expected: machine.structural_parameters.len(),
                actual: arguments.len(),
            });
        }
        let mut scalar_arrays = ScalarArrayBindings::new_local(self.local_account.as_ref());
        if arguments.is_empty() {
            return Ok(StructuralCallArguments {
                local_identity_cursor: self.local_structural_identities.cursor(),
                descriptor_parameters: None,
                values: DensePlaceRows::new_local(self.local_account.as_ref()),
                aggregate_backings: DensePlaceRows::new_local(self.local_account.as_ref()),
                byte_sequences: DensePlaceRows::new_local(self.local_account.as_ref()),
                primitive_loans: DensePlaceRows::new_local(self.local_account.as_ref()),
                scalar_arrays,
                element_views: DensePlaceRows::new_local(self.local_account.as_ref()),
            });
        }
        let types = self.structural_types();
        let has_owned_scalar_array = machine.structural_parameters.iter().any(|parameter| {
            parameter.access == StructuralAccess::Owned
                && types
                    .scalar_array_leaf_shape(parameter.structural_type)
                    .is_some()
        });
        let mut owned_opaque_parameters = Vec::new();
        let mut owned_opaque_arguments = Vec::new();
        let mut opened_owners = Vec::new();
        if has_owned_scalar_array {
            owned_opaque_parameters.reserve(arguments.len());
            owned_opaque_arguments.reserve(arguments.len());
            for (index, (parameter, argument)) in machine
                .structural_parameters
                .iter()
                .zip(arguments)
                .enumerate()
            {
                if parameter.access == StructuralAccess::Owned
                    && types
                        .scalar_array_leaf_shape(parameter.structural_type)
                        .is_some()
                {
                    let value = self.prepare_scalar_array_argument(machine, parameter, argument)?;
                    scalar_arrays.publish(parameter.place, value)?;
                } else {
                    if let Some((operation, contract)) = opened
                        && !matches!(
                            argument.path.last(),
                            Some(terminal_psi::StructuralPathSegment::Referent)
                        )
                        && let Some(public_type) = self
                            .program
                            .package_sites()?
                            .invocation_argument(self.current_machine, operation.id, index)
                    {
                        let public = contract
                            .structural_parameters
                            .get(index)
                            .ok_or_else(malformed)?;
                        if public.structural_type != public_type
                            || public.access != argument.access
                            || argument.access != parameter.access
                            || (parameter.access == StructuralAccess::Owned
                                && !argument.path.is_empty())
                        {
                            return Err(malformed());
                        }
                        opened_owners.push((owned_opaque_parameters.len(), public));
                    }
                    owned_opaque_parameters.push(parameter.clone());
                    owned_opaque_arguments.push(argument.clone());
                }
            }
        } else if let Some((operation, contract)) = opened {
            for (index, (parameter, argument)) in machine
                .structural_parameters
                .iter()
                .zip(arguments)
                .enumerate()
            {
                if !matches!(
                    argument.path.last(),
                    Some(terminal_psi::StructuralPathSegment::Referent)
                ) && let Some(public_type) = self.program.package_sites()?.invocation_argument(
                    self.current_machine,
                    operation.id,
                    index,
                ) {
                    let public = contract
                        .structural_parameters
                        .get(index)
                        .ok_or_else(malformed)?;
                    if public.structural_type != public_type
                        || public.access != argument.access
                        || argument.access != parameter.access
                        || (parameter.access == StructuralAccess::Owned
                            && !argument.path.is_empty())
                    {
                        return Err(malformed());
                    }
                    opened_owners.push((index, public));
                }
            }
        }
        let (opaque_parameters, opaque_arguments): (
            &[terminal_psi::StructuralParameterDeclaration],
            &[StructuralArgument],
        ) = if has_owned_scalar_array {
            (&owned_opaque_parameters, &owned_opaque_arguments)
        } else {
            (&machine.structural_parameters, arguments)
        };
        if opaque_parameters.is_empty() {
            return Ok(StructuralCallArguments {
                local_identity_cursor: self.local_structural_identities.cursor(),
                descriptor_parameters: Some(Vec::new()),
                values: DensePlaceRows::new_local(self.local_account.as_ref()),
                aggregate_backings: DensePlaceRows::new_local(self.local_account.as_ref()),
                byte_sequences: DensePlaceRows::new_local(self.local_account.as_ref()),
                primitive_loans: DensePlaceRows::new_local(self.local_account.as_ref()),
                scalar_arrays,
                element_views: DensePlaceRows::new_local(self.local_account.as_ref()),
            });
        }
        let provenance = self.structural_argument_provenance(opaque_arguments)?;
        let mut boundary = self
            .prepare_boundary_arguments(opaque_parameters, opaque_arguments)
            .map_err(|error| error.in_argument_preparation("resolve argument carriers"))?;
        // The dispatch already proved that the stored descriptor instantiates
        // this exact opening. Change only the public names on the owned value.
        for (index, public) in opened_owners {
            let value = boundary.values.get_mut(index).ok_or_else(malformed)?;
            let concrete = &opaque_parameters[index];
            if value.structural_type != public.structural_type
                || value.qualifications != public.qualifications
                || value.projected_qualifications != public.projected_qualifications
            {
                return Err(malformed());
            }
            value.structural_type = concrete.structural_type;
            value.qualifications.clone_from(&concrete.qualifications);
            value
                .projected_qualifications
                .clone_from(&concrete.projected_qualifications);
        }
        let mut prepared = boundary
            .into_call_arguments(
                opaque_parameters,
                self,
                Some(StructuralArgumentSources {
                    arguments: opaque_arguments,
                    provenance: &provenance,
                }),
            )
            .map_err(|error| error.in_argument_preparation("admit argument carriers"))?;
        prepared.descriptor_parameters = has_owned_scalar_array.then_some(owned_opaque_parameters);
        prepared.scalar_arrays = scalar_arrays;
        Ok(prepared)
    }
}
