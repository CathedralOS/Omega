// Controlled mutable vs. read-only context wrapper for Stage 05a body lowering.
//
// In parallel body lowering, workers run over `BodyContext::ReadOnly`: `Deref`
// exposes all read-only lookups on `SideTableContext` directly while every
// interning/materialization call checks existing tables first and marks
// `needs_serial_intern = true` on a cache miss so the machine is cleanly
// lowered serially in exact slot order without mutating shared context state.

use semantic_vocabulary::{
    BoundaryMachineId, CallableContractId, IeeeFloatFormat, MachineDescriptorId, MachineId,
    ScalarApplicationId, ScalarType, StructuralTypeId,
};
use syntax_trees::item::{DataDefinition, ItemHandle, TypeParameter};
use syntax_trees::types::TypeReferenceHandle;
use terminal_check_tables::Checked;
use terminal_psi::{StructuralAccess, StructuralMultiplicity};
use typed_trees::side_table::TypeId;

use super::super::context::SideTableContext;
use crate::Unserved;
use crate::body::{Qualification, Signature, ValueType};

const DEFERRED_SERIAL_INTERN_DETAIL: &str = "deferred serial body interning";

pub(in crate::side_table_lowering) enum BodyContext<'a, 'ctx> {
    Mutable(&'a mut SideTableContext<'ctx>),
    ReadOnly {
        context: &'a SideTableContext<'ctx>,
        needs_serial_intern: bool,
        active_type_parameters: Option<arena::HandleSpan<TypeParameter>>,
        active_spec_type_arg_refs: Vec<TypeReferenceHandle>,
        active_const_overrides: &'a [(usize, u64)],
        carriers: &'a [super::QualifiedCarrier],
        qualified_arguments: Vec<(MachineId, usize, ValueType)>,
        issued_domains: &'a mut Vec<(crate::body::DomainInstance, Option<ValueType>)>,
    },
}

impl<'ctx> std::ops::Deref for BodyContext<'_, 'ctx> {
    type Target = SideTableContext<'ctx>;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Mutable(context) => context,
            Self::ReadOnly { context, .. } => context,
        }
    }
}

impl<'a, 'ctx> BodyContext<'a, 'ctx> {
    pub(super) fn read_only(
        context: &'a SideTableContext<'ctx>,
        active_type_parameters: Option<arena::HandleSpan<TypeParameter>>,
        active_spec_type_arg_refs: Vec<TypeReferenceHandle>,
        active_const_overrides: &'a [(usize, u64)],
        carriers: &'a [super::QualifiedCarrier],
        issued_domains: &'a mut Vec<(crate::body::DomainInstance, Option<ValueType>)>,
    ) -> Self {
        issued_domains.clear();
        Self::ReadOnly {
            context,
            needs_serial_intern: false,
            carriers,
            active_const_overrides,
            active_type_parameters,
            active_spec_type_arg_refs,
            qualified_arguments: Vec::new(),
            issued_domains,
        }
    }

    #[inline]
    pub(super) fn needs_serial_intern(&self) -> bool {
        matches!(
            self,
            Self::ReadOnly {
                needs_serial_intern: true,
                ..
            }
        )
    }

    #[inline]
    pub(super) fn defer_to_serial(
        &mut self,
        machine_id: MachineId,
    ) -> terminal_check_tables::Refusal {
        if let Self::ReadOnly {
            needs_serial_intern,
            ..
        } = self
        {
            *needs_serial_intern = true;
        }
        Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id)
    }

    #[inline]
    pub(in crate::side_table_lowering) fn as_mut_or_defer(
        &mut self,
        machine_id: MachineId,
    ) -> Checked<&mut SideTableContext<'ctx>> {
        match self {
            Self::Mutable(context) => Ok(context),
            Self::ReadOnly {
                needs_serial_intern,
                ..
            } => {
                *needs_serial_intern = true;
                Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
            }
        }
    }

    #[inline]
    pub(super) fn active_type_parameters(&self) -> Option<arena::HandleSpan<TypeParameter>> {
        match self {
            Self::Mutable(context) => context.active_type_parameters,
            Self::ReadOnly {
                active_type_parameters,
                ..
            } => *active_type_parameters,
        }
    }

    #[inline]
    pub(super) fn active_spec_type_arg_refs(&self) -> &[TypeReferenceHandle] {
        match self {
            Self::Mutable(context) => &context.active_spec_type_arg_refs,
            Self::ReadOnly {
                active_spec_type_arg_refs,
                ..
            } => active_spec_type_arg_refs,
        }
    }

    #[inline]
    pub(super) fn active_const_overrides(&self) -> &[(usize, u64)] {
        match self {
            Self::Mutable(context) => &context.active_const_overrides,
            Self::ReadOnly {
                active_const_overrides,
                ..
            } => active_const_overrides,
        }
    }

    pub(super) fn push_qualified_argument(
        &mut self,
        target: MachineId,
        arg_pos: usize,
        actual: ValueType,
    ) {
        match self {
            Self::Mutable(context) => {
                context.qualified_arguments.push((target, arg_pos, actual));
            }
            Self::ReadOnly {
                qualified_arguments,
                ..
            } => {
                qualified_arguments.push((target, arg_pos, actual));
            }
        }
    }

    pub(super) fn take_qualified_arguments(&mut self) -> Vec<(MachineId, usize, ValueType)> {
        match self {
            Self::Mutable(_) => Vec::new(),
            Self::ReadOnly {
                qualified_arguments,
                ..
            } => std::mem::take(qualified_arguments),
        }
    }

    pub(in crate::side_table_lowering) fn intern_reference_record(
        &mut self,
        machine_id: MachineId,
        referent: ValueType,
        access: StructuralAccess,
    ) -> Checked<StructuralTypeId> {
        match self {
            Self::Mutable(context) => context.intern_reference_record(machine_id, referent, access),
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_reference_record(machine_id, referent, access)? {
                Some(id) => Ok(id),
                None => {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
                }
            },
        }
    }

    pub(super) fn intern_scalar_element_record(
        &mut self,
        scalar_type: ScalarType,
        qualification: Qualification,
    ) -> StructuralTypeId {
        match self {
            Self::Mutable(context) => {
                context.intern_scalar_element_record(scalar_type, qualification)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_scalar_element_record(scalar_type, qualification) {
                Some(id) => id,
                None => {
                    *needs_serial_intern = true;
                    StructuralTypeId::new(1).expect("nonzero placeholder structural id")
                }
            },
        }
    }

    pub(super) fn intern_collection_view_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
        access: StructuralAccess,
    ) -> StructuralTypeId {
        match self {
            Self::Mutable(context) => {
                context.intern_collection_view_record(element, qualification, access)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_collection_view_record(element, qualification, access) {
                Some(id) => id,
                None => {
                    *needs_serial_intern = true;
                    StructuralTypeId::new(1).expect("nonzero placeholder structural id")
                }
            },
        }
    }

    pub(super) fn intern_unborrowed_slice_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
    ) -> StructuralTypeId {
        match self {
            Self::Mutable(context) => {
                context.intern_unborrowed_slice_record(element, qualification)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_unborrowed_slice_record(element, qualification) {
                Some(id) => id,
                None => {
                    *needs_serial_intern = true;
                    StructuralTypeId::new(1).expect("nonzero placeholder structural id")
                }
            },
        }
    }

    pub(super) fn intern_fixed_array_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
        length: u64,
        multiplicity: StructuralMultiplicity,
    ) -> StructuralTypeId {
        match self {
            Self::Mutable(context) => {
                context.intern_fixed_array_record(element, qualification, length, multiplicity)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_fixed_array_record(element, qualification, length) {
                Some(id) => id,
                None => {
                    *needs_serial_intern = true;
                    StructuralTypeId::new(1).expect("nonzero placeholder structural id")
                }
            },
        }
    }

    pub(super) fn intern_bounded_owned_bytes_record(&mut self, capacity: u64) -> StructuralTypeId {
        match self {
            Self::Mutable(context) => context.intern_bounded_owned_bytes_record(capacity),
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_bounded_owned_bytes_record(capacity) {
                Some(id) => id,
                None => {
                    *needs_serial_intern = true;
                    StructuralTypeId::new(1).expect("nonzero placeholder structural id")
                }
            },
        }
    }

    pub(super) fn intern_float_unary_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        format: IeeeFloatFormat,
    ) -> BoundaryMachineId {
        match self {
            Self::Mutable(context) => context.intern_float_unary_boundary(operation, format),
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_float_unary_boundary(operation, format) {
                Some(id) => id,
                None => {
                    *needs_serial_intern = true;
                    BoundaryMachineId::new(1).expect("nonzero placeholder boundary id")
                }
            },
        }
    }

    pub(super) fn intern_float_binary_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        format: IeeeFloatFormat,
        is_comparison: bool,
    ) -> BoundaryMachineId {
        match self {
            Self::Mutable(context) => {
                context.intern_float_binary_boundary(operation, format, is_comparison)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_float_binary_boundary(operation, format, is_comparison) {
                Some(id) => id,
                None => {
                    *needs_serial_intern = true;
                    BoundaryMachineId::new(1).expect("nonzero placeholder boundary id")
                }
            },
        }
    }

    pub(super) fn intern_float_operator_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        parameters: Vec<ValueType>,
        result_type: ValueType,
        requires: Vec<semantic_vocabulary::Proposition>,
    ) -> BoundaryMachineId {
        match self {
            Self::Mutable(context) => {
                context.intern_float_operator_boundary(operation, parameters, result_type, requires)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => {
                match context.lookup_float_operator_boundary(operation, &parameters, result_type) {
                    Some(id) => id,
                    None => {
                        *needs_serial_intern = true;
                        BoundaryMachineId::new(1).expect("nonzero placeholder boundary id")
                    }
                }
            }
        }
    }

    pub(super) fn intern_callable_contract(
        &mut self,
        identity: String,
        signature: Signature,
        requires_origins: Vec<Option<usize>>,
        invocations: Vec<crate::publication::reach::SourceInvocation>,
    ) -> CallableContractId {
        match self {
            Self::Mutable(context) => {
                context.intern_callable_contract(identity, signature, requires_origins, invocations)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => {
                match context.lookup_callable_contract(&signature, &requires_origins, &invocations)
                {
                    Some(id) => id,
                    None => {
                        *needs_serial_intern = true;
                        CallableContractId::new(1).expect("nonzero placeholder contract id")
                    }
                }
            }
        }
    }

    pub(super) fn intern_machine_descriptor(
        &mut self,
        machine: MachineId,
        contract: CallableContractId,
        application: String,
        requirement: Option<String>,
    ) -> MachineDescriptorId {
        match self {
            Self::Mutable(context) => {
                context.intern_machine_descriptor(machine, contract, application, requirement)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_machine_descriptor(machine, contract) {
                Some(id) => id,
                None => {
                    *needs_serial_intern = true;
                    MachineDescriptorId::new(1).expect("nonzero placeholder descriptor id")
                }
            },
        }
    }

    pub(super) fn intern_layout_observation(
        &mut self,
        machine_id: MachineId,
        subject: StructuralTypeId,
        measurement: terminal_psi::LayoutMeasurement,
    ) -> Checked<ScalarApplicationId> {
        match self {
            Self::Mutable(context) => {
                context.intern_layout_observation(machine_id, subject, measurement)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_layout_observation(machine_id, subject, measurement)? {
                Some(id) => Ok(id),
                None => {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
                }
            },
        }
    }

    pub(super) fn intern_deferred_const_scalar_application(
        &mut self,
        machine_id: MachineId,
        const_symbol_id: u32,
        item_handle: ItemHandle,
    ) -> Checked<ScalarApplicationId> {
        match self {
            Self::Mutable(context) => context.intern_deferred_const_scalar_application(
                machine_id,
                const_symbol_id,
                item_handle,
            ),
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context
                .lookup_deferred_const_scalar_application(machine_id, const_symbol_id)?
            {
                Some(id) => Ok(id),
                None => {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
                }
            },
        }
    }

    pub(in crate::side_table_lowering) fn lower_type(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        match self {
            Self::Mutable(context) => context.lower_type(machine_id, type_id, spec_type_arguments),
            Self::ReadOnly {
                context,
                needs_serial_intern,
                active_type_parameters,
                ..
            } => match context.lookup_type_read_only(
                machine_id,
                type_id,
                spec_type_arguments,
                *active_type_parameters,
            )? {
                Some(value) => Ok(value),
                None => {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
                }
            },
        }
    }

    pub(super) fn lower_type_for_reference(
        &mut self,
        machine_id: MachineId,
        type_reference: TypeReferenceHandle,
        type_id: TypeId,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        match self {
            Self::Mutable(context) => context.lower_type_for_reference(
                machine_id,
                type_reference,
                type_id,
                spec_type_arguments,
            ),
            Self::ReadOnly {
                context,
                needs_serial_intern,
                active_type_parameters,
                active_spec_type_arg_refs,
                ..
            } => match context.lookup_type_for_reference_read_only(
                machine_id,
                type_reference,
                type_id,
                spec_type_arguments,
                *active_type_parameters,
                active_spec_type_arg_refs,
            )? {
                Some(value) => Ok(value),
                None => {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
                }
            },
        }
    }

    pub(super) fn qualified_scalar_carrier_record(
        &mut self,
        machine_id: MachineId,
        base_id: StructuralTypeId,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> Checked<StructuralTypeId> {
        match self {
            Self::Mutable(context) => {
                context.qualified_scalar_carrier_record(machine_id, base_id, scalar, qualification)
            }
            Self::ReadOnly {
                carriers,
                needs_serial_intern,
                ..
            } => {
                match super::QualifiedCarrier::lookup_qualified_scalar_carrier_record(
                    carriers,
                    base_id,
                    scalar,
                    qualification,
                ) {
                    Some(id) => Ok(id),
                    None => {
                        *needs_serial_intern = true;
                        Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn materialize_data_record(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        definition: &DataDefinition,
        type_args: &[u32],
        spec_type_arguments: &[u32],
        cache_type_id: Option<TypeId>,
    ) -> Checked<StructuralTypeId> {
        let context = self.as_mut_or_defer(machine_id)?;
        context.materialize_data_record(
            machine_id,
            owner_symbol,
            definition,
            type_args,
            spec_type_arguments,
            cache_type_id,
        )
    }

    pub(super) fn stored_field_type(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        field_type: TypeId,
        lowered: ValueType,
    ) -> Checked<ValueType> {
        let context = self.as_mut_or_defer(machine)?;
        context.stored_field_type(machine, reference, field_type, lowered)
    }

    pub(super) fn resident_qualification(
        &mut self,
        machine: MachineId,
        scalar: ScalarType,
        resident: TypeReferenceHandle,
        spec_type_arguments: &[u32],
    ) -> Checked<Qualification> {
        let context = self.as_mut_or_defer(machine)?;
        context.resident_qualification(machine, scalar, resident, spec_type_arguments)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn application_for_definition(
        &mut self,
        machine: MachineId,
        definition: &syntax_trees::item::DomainDefinition,
        carrier: Option<ValueType>,
        include_ancestors: bool,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
        spec_type_arguments: &[u32],
    ) -> Checked<crate::body::DomainSet> {
        match self {
            Self::Mutable(context) => super::super::access::application_for_definition(
                context,
                machine,
                definition,
                carrier,
                include_ancestors,
                arguments,
                spec_type_arguments,
            ),
            Self::ReadOnly {
                context,
                needs_serial_intern,
                active_type_parameters,
                active_spec_type_arg_refs,
                issued_domains,
                ..
            } => match super::super::access::lookup_application_for_definition_read_only(
                context,
                machine,
                definition,
                carrier,
                include_ancestors,
                arguments,
                spec_type_arguments,
                *active_type_parameters,
                active_spec_type_arg_refs,
                issued_domains,
            )? {
                Some(set) => Ok(set),
                None => {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine))
                }
            },
        }
    }

    pub(super) fn nominal_instance(
        &mut self,
        machine: MachineId,
        carrier: StructuralTypeId,
        domain: symbol_resolved_trees::side_table::SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
        specialization: &[u32],
    ) -> Checked<Option<crate::body::DomainInstance>> {
        match self {
            Self::Mutable(context) => {
                context.nominal_instance(machine, carrier, domain, arguments, specialization)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                active_type_parameters,
                active_spec_type_arg_refs,
                ..
            } => match context.lookup_nominal_instance_read_only(
                machine,
                carrier,
                domain,
                arguments,
                specialization,
                *active_type_parameters,
                active_spec_type_arg_refs,
            )? {
                Some(result) => Ok(result),
                None => {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine))
                }
            },
        }
    }

    pub(super) fn lower_named_type_symbol(
        &mut self,
        machine_id: MachineId,
        symbol_raw: u32,
        type_id: Option<TypeId>,
    ) -> Checked<Option<ValueType>> {
        match self {
            Self::Mutable(context) => {
                context.lower_named_type_symbol(machine_id, symbol_raw, type_id)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => {
                if let Some(record_id) = context.record_for_symbol(symbol_raw) {
                    Ok(Some(ValueType::Record(
                        record_id,
                        Qualification::NONE,
                        crate::body::Regions::NONE,
                    )))
                } else {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
                }
            }
        }
    }

    pub(super) fn lower_service_reaches(
        &mut self,
        machine_id: MachineId,
        reaches: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    ) -> Checked<Vec<semantic_vocabulary::ServiceId>> {
        if reaches.is_empty() {
            return Ok(Vec::new());
        }
        match self {
            Self::Mutable(context) => Ok(context.lower_service_reaches(reaches)),
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_service_reaches(reaches) {
                Some(services) => Ok(services),
                None => {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
                }
            },
        }
    }

    pub(in crate::side_table_lowering) fn intern_service_key(
        &mut self,
        machine_id: MachineId,
        key: super::super::context::ServiceKey,
    ) -> Checked<semantic_vocabulary::ServiceId> {
        match self {
            Self::Mutable(context) => Ok(context.intern_service_key(key)),
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => {
                if let Some(existing_index) =
                    context.service_keys.iter().position(|entry| entry == &key)
                    && let Some(id) = semantic_vocabulary::ServiceId::new(existing_index as u64 + 1)
                {
                    return Ok(id);
                }
                *needs_serial_intern = true;
                Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine_id))
            }
        }
    }

    pub(super) fn scalar_nominal_with_ancestors(
        &mut self,
        machine: MachineId,
        scalar: ScalarType,
        domain: symbol_resolved_trees::side_table::SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Checked<Vec<crate::body::DomainInstance>> {
        match self {
            Self::Mutable(context) => {
                context.scalar_nominal_with_ancestors(machine, scalar, domain, arguments)
            }
            Self::ReadOnly {
                context,
                needs_serial_intern,
                ..
            } => match context.lookup_scalar_nominal_with_ancestors_read_only(
                machine, scalar, domain, arguments,
            )? {
                Some(instances) => Ok(instances),
                None => {
                    *needs_serial_intern = true;
                    Err(Unserved::Machine(DEFERRED_SERIAL_INTERN_DETAIL).at_machine(machine))
                }
            },
        }
    }
}
