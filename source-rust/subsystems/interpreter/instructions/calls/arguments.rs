use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::custody::StructuralArgumentSources;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::runtime_rows::RuntimeRows;
use crate::storage::scalar_array::ScalarArrayBindings;
use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId};
use terminal_psi::{
    ArrayExtent, StructuralAccess, StructuralArgument, StructuralParameterDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape,
};

fn is_literal_scalar_array(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    root: StructuralTypeId,
) -> bool {
    let Some(first) = types.get(&root) else {
        return false;
    };
    if !matches!(
        first.shape,
        StructuralTypeShape::FixedArray {
            length: ArrayExtent::Literal(_),
            ..
        }
    ) {
        return false;
    }
    let limit = types.values().len();
    let mut current = root;
    let mut leaf_count = Some(1_u64);
    let mut empty = false;
    let mut saw_array = false;
    for _ in 0..limit {
        let Some(declaration) = types.get(&current) else {
            return false;
        };
        match declaration.shape {
            StructuralTypeShape::FixedArray {
                element,
                length: ArrayExtent::Literal(length),
            } => {
                saw_array = true;
                empty |= length == 0;
                leaf_count = leaf_count.and_then(|count| count.checked_mul(length));
                current = element;
            }
            StructuralTypeShape::PrimitiveScalar(_) if saw_array => {
                return empty || leaf_count.is_some();
            }
            _ => return false,
        }
    }
    false
}

pub(crate) struct StructuralCallArguments {
    pub(crate) local_identity_cursor: Option<u64>,
    pub(crate) descriptor_parameters: Vec<StructuralParameterDeclaration>,
    pub(crate) values: RuntimeRows<PlaceId, TerminalStructuralValue>,
    pub(crate) aggregate_backings:
        RuntimeRows<PlaceId, crate::storage::reference::AggregateBacking>,
    pub(crate) byte_sequences: RuntimeRows<PlaceId, ByteSequenceBinding>,
    pub(crate) primitive_loans:
        RuntimeRows<PlaceId, crate::storage::primitive_storage::PrimitiveLoan>,
    pub(crate) scalar_arrays: ScalarArrayBindings,
    pub(crate) element_views: RuntimeRows<PlaceId, crate::storage::element_views::ElementView>,
}

impl StructuralCallArguments {
    pub(crate) fn validate_carrier_partition(
        &self,
        parameters: &[StructuralParameterDeclaration],
    ) -> Result<(), TerminalInterpretError> {
        if self.values.len() + self.scalar_arrays.len() != parameters.len()
            || self.descriptor_parameters.len() != self.values.len()
        {
            return Err(malformed());
        }
        let mut descriptors = self.descriptor_parameters.iter();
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
        let mut scalar_arrays = ScalarArrayBindings::new(self.account.as_ref());
        if arguments.is_empty() {
            return Ok(StructuralCallArguments {
                local_identity_cursor: self.local_structural_identities.cursor(),
                descriptor_parameters: Vec::new(),
                values: RuntimeRows::new(self.account.as_ref()),
                aggregate_backings: RuntimeRows::new(self.account.as_ref()),
                byte_sequences: RuntimeRows::new(self.account.as_ref()),
                primitive_loans: RuntimeRows::new(self.account.as_ref()),
                scalar_arrays,
                element_views: RuntimeRows::new(self.account.as_ref()),
            });
        }
        let types = self.structural_types();
        let mut opaque_parameters = Vec::new();
        let mut opaque_arguments = Vec::new();
        let mut opened_owners = Vec::new();
        for (index, (parameter, argument)) in machine
            .structural_parameters
            .iter()
            .zip(arguments)
            .enumerate()
        {
            if parameter.access == StructuralAccess::Owned
                && is_literal_scalar_array(&types, parameter.structural_type)
            {
                let value = self.prepare_scalar_array_argument(machine, parameter, argument)?;
                scalar_arrays.publish(parameter.place, value)?;
            } else {
                if let Some((operation, contract)) = opened
                    && !matches!(
                        argument.path.last(),
                        Some(terminal_psi::StructuralPathSegment::Referent)
                    )
                    && let Some(public_type) = self.program.package_sites()?.invocation_argument(
                        self.current_machine,
                        operation.id,
                        index,
                    )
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
                    opened_owners.push((opaque_parameters.len(), public));
                }
                opaque_parameters.push(parameter.clone());
                opaque_arguments.push(argument.clone());
            }
        }
        if opaque_parameters.is_empty() {
            return Ok(StructuralCallArguments {
                local_identity_cursor: self.local_structural_identities.cursor(),
                descriptor_parameters: Vec::new(),
                values: RuntimeRows::new(self.account.as_ref()),
                aggregate_backings: RuntimeRows::new(self.account.as_ref()),
                byte_sequences: RuntimeRows::new(self.account.as_ref()),
                primitive_loans: RuntimeRows::new(self.account.as_ref()),
                scalar_arrays,
                element_views: RuntimeRows::new(self.account.as_ref()),
            });
        }
        let provenance = self.structural_argument_provenance(&opaque_arguments)?;
        let mut boundary = self
            .prepare_boundary_arguments(&opaque_parameters, &opaque_arguments)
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
                &opaque_parameters,
                &types,
                &self.array_initialization.cases(&self.structural_cases),
                Some(StructuralArgumentSources {
                    arguments: &opaque_arguments,
                    provenance: &provenance,
                }),
                self.account.as_ref(),
            )
            .map_err(|error| error.in_argument_preparation("admit argument carriers"))?;
        prepared.scalar_arrays = scalar_arrays;
        Ok(prepared)
    }
}
