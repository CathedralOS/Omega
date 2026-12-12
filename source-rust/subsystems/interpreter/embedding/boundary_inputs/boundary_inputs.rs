/*
    Host-supplied structural entry inputs and their pre-execution validation
    and binding into Terminal Psi runtime storage.

    We bind complete structural contents, scalar and boolean fields, fixed byte
    arrays, case memberships, and established access-view referents before
    committing invocation custody.
*/

pub(crate) mod access_views;
#[path = "byte_arrays/byte_arrays.rs"]
pub(crate) mod byte_arrays;
pub(crate) mod case_membership;
pub(crate) mod contents;
pub(crate) mod initialization;
pub(crate) mod scalar_fields;

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::access_views::TerminalAccessViewEstablishment;
use crate::boundary::structural_inputs::byte_arrays::TerminalStructuralByteArrayValue;
use crate::boundary::structural_inputs::scalar_fields::TerminalStructuralScalarFieldValue;
use crate::boundary::values::StructuralRuntimePlace;
use crate::boundary::values::{
    TerminalStructuralBooleanFieldValue, TerminalStructuralPrimitiveValue, TerminalStructuralValue,
};
use crate::embedding::program::AdmittedTerminalProgram;
use crate::engine::custody::{bind_structural_primitive_values, verified_structural_place};
use crate::engine::execution::TerminalExecution;
use crate::storage::runtime_rows::RuntimeRows;
use crate::storage::structural_storage::HostStructuralPayload;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalEstablishedErasedField {
    pub argument_index: u32,
    pub field_path: Vec<String>,
    pub carrier_type_identity: String,
}

/// Host-issued value for an empty packed record at a borrowed root or inline field.
/// The issued value is separate from its replaceable guest storage home.
/// The host must own that value; binding checks local shape and identity
/// separation, and does not establish the host's external ownership.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalProjectedHostAtom {
    pub argument_index: u32,
    pub path: Vec<terminal_psi::StructuralPathSegment>,
    pub value: TerminalStructuralValue,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct TerminalStructuralInputs<'input> {
    pub arguments: &'input [TerminalStructuralValue],
    pub projected_host_atoms: &'input [TerminalProjectedHostAtom],
    pub contents: &'input [contents::TerminalStructuralContents],
    pub zero_initialized_arguments: &'input [u32],
    /// Complete immutable sequences replacing empty top-level view fields.
    pub zero_initialized_sequence_overrides: &'input [contents::TerminalStructuralContents],
    pub zero_initialized_scalar_overrides: &'input [TerminalStructuralScalarFieldValue],
    pub established_erased_fields: &'input [TerminalEstablishedErasedField],
    pub scalar_fields: &'input [TerminalStructuralScalarFieldValue],
    pub boolean_fields: &'input [TerminalStructuralBooleanFieldValue],
    pub primitive_values: &'input [TerminalStructuralPrimitiveValue],
    pub byte_arrays: &'input [TerminalStructuralByteArrayValue],
    pub access_view_establishments: &'input [TerminalAccessViewEstablishment],
    pub private_entry_ram: &'input [psi_entry_memory::CheckedPrivateEntryRamRecipe],
}

impl TerminalExecution<'_> {
    pub(crate) fn bind_entry_storage(
        &mut self,
        inputs: TerminalStructuralInputs<'_>,
        program: &AdmittedTerminalProgram<'_>,
        machine: &terminal_psi::TerminalMachine,
    ) -> Result<(), TerminalInterpretError> {
        for argument_index in inputs.zero_initialized_arguments {
            let parameter = machine
                .structural_parameters
                .get(*argument_index as usize)
                .ok_or(TerminalInterpretError::ZeroInitializedArgumentInvalid {
                    argument_index: *argument_index,
                })?;
            let value =
                verified_structural_place(&self.structural_values, parameter.place).cloned()?;
            let identities = &program.catalogs.identities;
            let established_fields = inputs
                .established_erased_fields
                .iter()
                .filter(|field| field.argument_index == *argument_index)
                .map(|field| -> Result<_, TerminalInterpretError> {
                    let field_path = field
                        .field_path
                        .iter()
                        .map(|segment| identities.index_of(segment))
                        .collect::<Option<Vec<_>>>()
                        .ok_or(malformed())?;
                    let carrier_type_identity = identities
                        .index_of(&field.carrier_type_identity)
                        .ok_or(malformed())?;
                    Ok(terminal_semantics::EstablishedErasedStructuralField {
                        field_path,
                        carrier_type_identity,
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            self.materialize_zeroed_structural_storage_with_established_fields(
                parameter.place,
                &value,
                &established_fields,
            )?;
        }
        if !inputs.zero_initialized_scalar_overrides.is_empty() {
            scalar_fields::apply_zero_initialized_overrides(
                machine,
                &program.structural_types(),
                &self.structural_values,
                inputs.zero_initialized_scalar_overrides,
                &mut self.structural_scalar_fields,
                inputs.zero_initialized_arguments,
            )?;
        }
        self.bind_zeroed_sequences(
            inputs.zero_initialized_arguments,
            inputs.zero_initialized_sequence_overrides,
        )?;
        self.bind_structural_contents(inputs.contents)?;
        let mut initialized_arguments =
            Vec::with_capacity(inputs.zero_initialized_arguments.len() + inputs.contents.len());
        initialized_arguments.extend_from_slice(inputs.zero_initialized_arguments);
        initialized_arguments.extend(
            inputs
                .contents
                .iter()
                .map(|contents| contents.argument_index),
        );
        let primitive_storage = self.structural_primitive_storage.take();
        let (storage, entry_places) = bind_structural_primitive_values(
            machine,
            &program.structural_types(),
            &self.structural_values,
            inputs.primitive_values,
            primitive_storage,
            &initialized_arguments,
            self.account.as_ref(),
        )?;
        self.structural_primitive_storage = storage;
        self.structural_primitive_entry_places = entry_places;
        let scalar_fields = self.structural_scalar_fields.take();
        self.structural_scalar_fields = scalar_fields::bind(
            machine,
            &program.structural_types(),
            &self.structural_values,
            inputs.scalar_fields,
            scalar_fields,
            &initialized_arguments,
        )?;
        self.establish_private_entry_ram(
            inputs.private_entry_ram,
            inputs.access_view_establishments,
        )?;
        self.bind_projected_host_atoms(machine, inputs.projected_host_atoms)?;
        // The static claims protected argument storage while it was being
        // installed. Only claims under its selected cases enter execution.
        if !machine.entry_claims.is_empty() {
            let structural_types = program.structural_types();
            let active_cases = self.array_initialization.cases(&self.structural_cases);
            for entry in &machine.entry_claims {
                if !crate::boundary::structural_inputs::case_membership::case_projection_is_active(
                    &structural_types,
                    &self.structural_values,
                    &active_cases,
                    entry.input,
                    &entry.path,
                )? {
                    self.live_claims.remove(&entry.claim);
                }
            }
        }
        Ok(())
    }

    fn bind_projected_host_atoms(
        &mut self,
        machine: &terminal_psi::TerminalMachine,
        atoms: &[crate::TerminalProjectedHostAtom],
    ) -> Result<(), TerminalInterpretError> {
        fn host_home_overlaps<Value>(
            rows: &RuntimeRows<StructuralRuntimePlace, Value>,
            home: &StructuralRuntimePlace,
        ) -> bool {
            if rows.is_empty() {
                return false;
            }
            if crate::storage::structural_storage::cells(rows, home)
                .next()
                .is_some()
            {
                return true;
            }
            let mut ancestor = home.clone();
            while ancestor.path.pop().is_some() {
                if rows.contains_key(&ancestor) {
                    return true;
                }
            }
            false
        }

        if atoms.is_empty() {
            return Ok(());
        }
        // The owned arguments can acquire whole-value payloads later.
        // Index their homes before admitting any projected payload.
        let mut owned_homes = RuntimeRows::new(self.account.as_ref());
        for parameter in &machine.structural_parameters {
            if parameter.access == terminal_psi::StructuralAccess::Owned {
                let value = verified_structural_place(&self.structural_values, parameter.place)?;
                owned_homes.insert(StructuralRuntimePlace::from(value), ())?;
            }
        }

        for atom in atoms {
            let parameter = machine
                .structural_parameters
                .get(atom.argument_index as usize)
                .ok_or_else(malformed)?;
            if parameter.access == terminal_psi::StructuralAccess::Owned {
                return Err(malformed());
            }
            let root = verified_structural_place(&self.structural_values, parameter.place)?;
            let selected = self.projected_empty_host_value(root, &atom.path)?;
            if !atom.value.path.is_empty()
                || atom.value.structural_type != selected.structural_type
                || atom.value.qualifications != selected.qualifications
                || atom.value.projected_qualifications != selected.projected_qualifications
            {
                return Err(malformed());
            }
            let home = StructuralRuntimePlace::from(&selected);
            if host_home_overlaps(&owned_homes, &home)
                || host_home_overlaps(&self.structural_host_atoms, &home)
            {
                return Err(malformed());
            }
            self.structural_host_atoms.insert(
                home,
                HostStructuralPayload::Opaque(atom.value.opaque_identity),
            )?;
        }
        Ok(())
    }
}
