// Boundary argument staging and mutable byte-buffer loan management.
//
// Before dispatching a boundary call or an internal/component machine call, we
// resolve every structural argument into `BoundaryArguments`:
// - Borrowed primitive scalars are captured as scalar loans (or routed into
//   `BoundaryStorageInputs` for host boundary calls).
// - Fixed arrays and byte sequences are resolved into `ElementView` or
//   `ByteSequenceBinding` companions (checking qualifications, capacities, and
//   active claims).
// - For host boundary calls (`resolve_boundary_arguments`), mutable byte
//   sequences are copied into `TerminalBoundaryByteBuffer`s via `writeback`,
//   and requested storage arguments are captured into `storage_inputs`.
//
// On completion, `validate_writeback` verifies every staged byte buffer and
// storage loan before `commit` and `commit_identity_cursor` publish mutations
// into execution state. For internal calls, `into_call_arguments` converts the
// staged companions into `StructuralCallArguments`.

// Scope boundary: this module owns argument-level staging and byte-sequence
// loan resolution. Per-buffer byte writeback lives in `writeback`, and
// structural/original-residence loan staging lives in `boundary_storage_inputs`.

pub(crate) mod writeback;

use crate::boundary::effects::storage_inputs::BoundaryStorageInputs;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralByteSequenceRuntimeField;
use crate::boundary::values::StructuralRuntimePlace;
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::calls::arguments::StructuralCallArguments;
use crate::engine::custody::{
    StructuralArgumentSources, bind_active_retained_arguments,
    bind_active_structural_arguments_owned, bind_validated_structural_places,
};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::ByteSequenceView;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::structural_identities::LocalStructuralIdentities;
use terminal_psi::ByteSequenceCarrier;
use terminal_psi::StructuralAccess;
use terminal_psi::StructuralArgument;
use terminal_psi::StructuralMultiplicity;
use terminal_psi::StructuralParameterDeclaration;
use terminal_psi::StructuralPathSegment;
use terminal_psi::StructuralTypeShape;
pub use writeback::TerminalBoundaryByteBuffer;
use writeback::{BoundaryByteBufferBinding, BoundaryByteWriteScope};

pub(crate) struct BoundaryArguments {
    local_identity_cursor: Option<u64>, // Staged local-identity allocator cursor; committed only when the call succeeds.
    pub(crate) values: Vec<TerminalStructuralValue>, // One entry per structural parameter, in declaration order.
    aggregate_backings: Vec<Option<crate::storage::reference::AggregateBacking>>, // Parallel to `values`.
    pub(crate) bytes: Vec<Option<Vec<u8>>>, // Pre-call byte snapshots passed in `TerminalEffect::BoundaryCall`.
    pub(crate) buffers: Vec<TerminalBoundaryByteBuffer>, // Mutable byte buffers handed to the host; paired 1:1 with `bindings`.
    pub(crate) storage_inputs: BoundaryStorageInputs,
    bindings: Vec<BoundaryByteBufferBinding>, // Writeback targets parallel to `buffers`.
    byte_sequences: Vec<Option<ByteSequenceBinding>>, // Parallel to `values`.
    primitive_loans: Vec<Option<crate::storage::primitive_storage::PrimitiveLoan>>, // Parallel to `values`.
    element_views: Vec<Option<crate::storage::element_views::ElementView>>, // Parallel to `values`.
}

impl BoundaryArguments {
    /// Extract byte descriptors whose checked backing can be lent across instances.
    /// Every other companion needs its own checked cross-instance carrier.
    pub(crate) fn take_component_byte_views(
        &mut self,
        original_identity_cursor: Option<u64>,
    ) -> Result<crate::SortedIdMap<usize, ByteSequenceBinding>, TerminalInterpretError> {
        if self.local_identity_cursor != original_identity_cursor
            || self.aggregate_backings.iter().any(Option::is_some)
            || self.bytes.iter().any(Option::is_some)
            || !self.buffers.is_empty()
            || !self.bindings.is_empty()
            || !self.storage_inputs.is_empty()
            || self.primitive_loans.iter().any(Option::is_some)
            || self.element_views.iter().any(Option::is_some)
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "component argument transport cannot discard storage or loan companions",
            ));
        }
        let mut views = crate::SortedIdMap::new();
        for (index, binding) in self.byte_sequences.iter_mut().enumerate() {
            match binding.take() {
                None => {}
                Some(
                    view @ (ByteSequenceBinding::Immutable(_)
                    | ByteSequenceBinding::MutableArray { .. }),
                ) => {
                    views.insert(index, view);
                }
                Some(_) => {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "component byte view requires its original storage backing",
                    ));
                }
            }
        }
        Ok(views)
    }

    pub(crate) fn reserve_host_result(
        &self,
        identities: &mut LocalStructuralIdentities,
        value: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        identities.reserve_host_at_cursor(value, self.local_identity_cursor)
    }

    pub(crate) fn byte_sequences_empty(&self) -> bool {
        self.byte_sequences.is_empty()
    }

    pub(crate) fn byte_sequences(&self) -> &[Option<ByteSequenceBinding>] {
        &self.byte_sequences
    }

    pub(crate) fn into_validated_call_arguments(
        self,
        parameters: &[StructuralParameterDeclaration],
        execution: &TerminalExecution<'_>,
    ) -> Result<StructuralCallArguments, TerminalInterpretError> {
        self.into_call_arguments_inner(parameters, execution, None, true)
    }

    pub(crate) fn into_call_arguments(
        self,
        parameters: &[StructuralParameterDeclaration],
        execution: &TerminalExecution<'_>,
        sources: Option<StructuralArgumentSources<'_, '_>>,
    ) -> Result<StructuralCallArguments, TerminalInterpretError> {
        self.into_call_arguments_inner(parameters, execution, sources, false)
    }

    fn into_call_arguments_inner(
        mut self,
        parameters: &[StructuralParameterDeclaration],
        execution: &TerminalExecution<'_>,
        sources: Option<StructuralArgumentSources<'_, '_>>,
        already_validated: bool,
    ) -> Result<StructuralCallArguments, TerminalInterpretError> {
        let types = &execution.structural_types();
        let account = execution.account.as_ref();
        if parameters.len() != self.values.len()
            || (!self.byte_sequences.is_empty() && parameters.len() != self.byte_sequences.len())
            || (!self.aggregate_backings.is_empty()
                && parameters.len() != self.aggregate_backings.len())
        {
            return Err(malformed());
        }
        if !self.byte_sequences.is_empty() {
            for ((parameter, value), binding) in parameters
                .iter()
                .zip(&mut self.values)
                .zip(&self.byte_sequences)
            {
                if parameter.access == StructuralAccess::Owned && binding.is_some() {
                    value.absorb_qualifications(&parameter.qualifications);
                }
            }
        }
        let values = match sources {
            Some(sources) => bind_active_retained_arguments(
                parameters,
                sources.arguments,
                &self.values,
                sources.provenance,
                &|argument_index, path| {
                    execution.live_membership_is_active(&self.values[argument_index], path)
                },
                types,
                account,
            ),
            None if already_validated && self.byte_sequences.is_empty() => {
                bind_validated_structural_places(parameters, self.values, account)
            }
            None => bind_active_structural_arguments_owned(
                parameters,
                self.values,
                types,
                &execution
                    .array_initialization
                    .cases(&execution.structural_cases),
                account,
            ),
        }
        .map_err(|error| error.in_argument_preparation("bind source memberships"))?;
        let aggregate_backings =
            crate::storage::runtime_rows::DensePlaceRows::from_rows(
                account,
                parameters.iter().zip(self.aggregate_backings).filter_map(
                    |(parameter, backing)| backing.map(|backing| (parameter.place, backing)),
                ),
            )?;
        let mut byte_sequences = crate::storage::runtime_rows::DensePlaceRows::new(account);
        let mut primitive_loans = crate::storage::runtime_rows::DensePlaceRows::new(account);
        for (parameter, loan) in parameters.iter().zip(self.primitive_loans) {
            if let Some(loan) = loan
                && (values.get(&parameter.place) != Some(&loan.referent)
                    || loan.access != parameter.access
                    || primitive_loans.insert(parameter.place, loan)?.is_some())
            {
                return Err(malformed());
            }
        }
        let mut element_views = crate::storage::runtime_rows::DensePlaceRows::new(account);
        for (parameter, view) in parameters.iter().zip(self.element_views) {
            let Some(view) = view else {
                continue;
            };
            let descriptor_home = values.get(&parameter.place).ok_or(malformed())?;
            let admitted = if parameter.access == StructuralAccess::Owned {
                let declaration = types.get(&parameter.structural_type).ok_or(malformed())?;
                view.owned_multiplicity(declaration) == Some(parameter.multiplicity)
                    && view.matches_descriptor_home(descriptor_home)
            } else {
                terminal_semantics::borrowed_storage_reference_ceiling(parameter, types)
                    .unwrap_or(parameter.access)
                    == view.access()
                    && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                    && if matches!(
                        types.get(&parameter.structural_type).map(|row| &row.shape),
                        Some(StructuralTypeShape::FixedArray { .. })
                    ) {
                        crate::storage::scalar_array::borrowed_array_memberships_match(
                            descriptor_home,
                            parameter,
                        )
                    } else {
                        descriptor_home.qualifications == parameter.qualifications
                            && terminal_semantics::view_descriptor_projected_qualifications(
                                types,
                                parameter.structural_type,
                                &parameter.projected_qualifications,
                            )
                    }
                    && view.matches_descriptor_home(descriptor_home)
            };
            if !admitted || element_views.insert(parameter.place, view)?.is_some() {
                return Err(malformed().in_argument_preparation("admit element-view companion"));
            }
        }
        for (parameter, binding) in parameters.iter().zip(self.byte_sequences) {
            let Some(binding) = binding else {
                continue;
            };
            let effective_access =
                terminal_semantics::borrowed_storage_reference_ceiling(parameter, types)
                    .unwrap_or(parameter.access);
            let access = match &binding {
                ByteSequenceBinding::Immutable(view)
                    if parameter.access == StructuralAccess::Owned
                        && view.matches_descriptor_home(
                            values.get(&parameter.place).ok_or(malformed())?,
                        ) =>
                {
                    StructuralAccess::Owned
                }
                ByteSequenceBinding::Representation(view)
                    if parameter.access == StructuralAccess::Owned
                        && view.matches_descriptor_home(
                            values.get(&parameter.place).ok_or(malformed())?,
                        ) =>
                {
                    StructuralAccess::Owned
                }
                ByteSequenceBinding::Representation(view)
                    if view.access() == StructuralAccess::MutableBorrow =>
                {
                    if effective_access == StructuralAccess::WriteOnlyBorrow {
                        StructuralAccess::WriteOnlyBorrow
                    } else {
                        StructuralAccess::MutableBorrow
                    }
                }
                ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                    StructuralAccess::SharedBorrow
                }
                ByteSequenceBinding::MutableField { .. }
                | ByteSequenceBinding::MutableOwner { .. }
                    if effective_access == StructuralAccess::WriteOnlyBorrow =>
                {
                    StructuralAccess::WriteOnlyBorrow
                }
                ByteSequenceBinding::MutableField { .. }
                | ByteSequenceBinding::MutableOwner { .. }
                | ByteSequenceBinding::MutableArray { .. } => StructuralAccess::MutableBorrow,
            };
            if effective_access != access
                || (parameter.multiplicity != StructuralMultiplicity::Unrestricted
                    && !terminal_semantics::view_descriptor_parameter(parameter, types))
                || !parameter.projected_qualifications.is_empty()
                || match &binding {
                    ByteSequenceBinding::MutableField { referent, .. }
                    | ByteSequenceBinding::MutableOwner { referent, .. } => {
                        referent.qualifications != parameter.qualifications
                    }
                    ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                        false
                    }
                    ByteSequenceBinding::MutableArray { referent, .. } => {
                        referent.qualifications != parameter.qualifications
                    }
                }
                || byte_sequences.insert(parameter.place, binding)?.is_some()
            {
                return Err(malformed());
            }
        }
        Ok(StructuralCallArguments {
            aggregate_backings,
            local_identity_cursor: self.local_identity_cursor,
            descriptor_parameters: None,
            values,
            byte_sequences,
            primitive_loans,
            scalar_arrays: crate::storage::scalar_array::ScalarArrayBindings::new(account),
            element_views,
        })
    }

    pub(crate) fn capture_reference_inputs(
        &mut self,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
        arguments: &[StructuralArgument],
        captures_result: bool,
    ) -> Result<(), TerminalInterpretError> {
        self.storage_inputs.capture_reference_inputs(
            declaration,
            arguments,
            &self.values,
            captures_result,
        )
    }

    pub(crate) fn prepare_reference_result(
        &mut self,
        execution: &TerminalExecution,
        regions: &[terminal_psi::TerminalDynamicReferenceRegion],
        exact_capture: bool,
        result: &terminal_psi::StructuralOperationResult,
        selection: &super::storage_inputs::TerminalBoundaryReferenceSelection,
    ) -> Result<crate::storage::reference::PreparedReference, TerminalInterpretError> {
        self.storage_inputs.prepare_reference_result(
            execution,
            regions,
            exact_capture,
            result,
            selection,
            &mut self.local_identity_cursor,
        )
    }

    pub(crate) fn validate_writeback(
        &mut self,
        execution: &TerminalExecution,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
    ) -> Result<(), TerminalInterpretError> {
        if self.buffers.len() != self.bindings.len() {
            return Err(malformed());
        }
        for (buffer, binding) in self.buffers.iter().zip(&self.bindings) {
            binding.validate(execution, buffer)?;
        }
        self.storage_inputs.validate_writeback(
            execution,
            declaration,
            &mut self.local_identity_cursor,
        )
    }

    pub(crate) fn commit(
        self,
        execution: &mut TerminalExecution,
    ) -> Result<(), TerminalInterpretError> {
        for (buffer, binding) in self.buffers.into_iter().zip(self.bindings) {
            binding.commit(execution, buffer)?;
        }
        self.storage_inputs.commit(execution)
    }

    pub(crate) fn prepare_original_storage(
        &mut self,
        execution: &mut TerminalExecution,
        handler: &mut impl crate::boundary::effects::TerminalEffectHandler,
        boundary: semantic_vocabulary::BoundaryMachineId,
        original: bool,
    ) -> Result<(), TerminalInterpretError> {
        self.storage_inputs.prepare_original_storage(
            execution,
            handler,
            boundary,
            &mut self.local_identity_cursor,
            original,
        )
    }

    pub(crate) fn commit_identity_cursor(&self, execution: &mut TerminalExecution) {
        execution
            .local_structural_identities
            .commit_cursor(self.local_identity_cursor);
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn resolve_boundary_arguments(
        &self,
        boundary: &terminal_psi::BoundaryMachineDeclaration,
        arguments: &[StructuralArgument],
        storage_arguments: &[usize],
        original: bool,
    ) -> Result<BoundaryArguments, TerminalInterpretError> {
        let parameters = &boundary.structural_parameters;
        if parameters.len() != arguments.len() {
            return Err(malformed());
        }
        let mut has_scalar_loan = false;
        for parameter in parameters {
            if parameter.access != StructuralAccess::Owned
                && matches!(
                    self.structural_declaration(parameter.structural_type)?
                        .shape,
                    StructuralTypeShape::PrimitiveScalar(_)
                )
            {
                has_scalar_loan = true;
                break;
            }
        }
        let mut resolved = if !has_scalar_loan {
            self.prepare_boundary_arguments(parameters, arguments)?
        } else if parameters.len() == 1 {
            let mut resolved = self.prepare_boundary_arguments(&[], &[])?;
            let value = resolved.storage_inputs.capture_scalar(
                self,
                &parameters[0],
                &arguments[0],
                0,
                &mut resolved.local_identity_cursor,
            )?;
            resolved.values.push(value);
            resolved
        } else {
            let mut ordinary_parameters = Vec::with_capacity(parameters.len());
            let mut ordinary_arguments = Vec::with_capacity(arguments.len());
            let mut scalar_indices = Vec::new();
            for (argument_index, (parameter, argument)) in
                parameters.iter().zip(arguments).enumerate()
            {
                let scalar_loan = parameter.access != StructuralAccess::Owned
                    && matches!(
                        self.structural_declaration(parameter.structural_type)?
                            .shape,
                        StructuralTypeShape::PrimitiveScalar(_)
                    );
                if scalar_loan {
                    scalar_indices.push(argument_index);
                } else {
                    ordinary_parameters.push(parameter.clone());
                    ordinary_arguments.push(argument.clone());
                }
            }
            let mut resolved =
                self.prepare_boundary_arguments(&ordinary_parameters, &ordinary_arguments)?;
            for argument_index in scalar_indices {
                let value = resolved.storage_inputs.capture_scalar(
                    self,
                    &parameters[argument_index],
                    &arguments[argument_index],
                    argument_index,
                    &mut resolved.local_identity_cursor,
                )?;
                resolved.values.insert(argument_index, value);
                if !resolved.aggregate_backings.is_empty() {
                    resolved.aggregate_backings.insert(argument_index, None);
                }
                if !resolved.byte_sequences.is_empty() {
                    resolved.byte_sequences.insert(argument_index, None);
                }
                if !resolved.primitive_loans.is_empty() {
                    resolved.primitive_loans.insert(argument_index, None);
                }
                if !resolved.element_views.is_empty() {
                    resolved.element_views.insert(argument_index, None);
                }
            }
            resolved
        };
        // Deduplicate `storage_arguments` in a stack `u64` bitmask for the
        // common <= 64-parameter case to avoid allocating a flag vector.
        let mut requested_mask: u64 = 0;
        let mut requested_flags: Vec<bool> = if parameters.len() > 64 {
            vec![false; parameters.len()]
        } else {
            Vec::new()
        };
        for &argument_index in storage_arguments {
            let parameter = parameters.get(argument_index).ok_or(malformed())?;
            let argument = arguments.get(argument_index).ok_or(malformed())?;
            if parameters.len() <= 64 {
                let bit = 1u64 << argument_index;
                if requested_mask & bit != 0 {
                    return Err(malformed());
                }
                requested_mask |= bit;
            } else {
                if requested_flags[argument_index] {
                    return Err(malformed());
                }
                requested_flags[argument_index] = true;
            }
            if original
                && matches!(
                    self.structural_declaration(parameter.structural_type)?
                        .shape,
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                )
            {
                resolved.storage_inputs.capture_byte_view(
                    self,
                    parameter,
                    &resolved.values[argument_index],
                    resolved
                        .byte_sequences
                        .get(argument_index)
                        .and_then(Option::as_ref)
                        .ok_or(malformed())?,
                    argument_index,
                )?;
                continue;
            }
            if !matches!(
                parameter.access,
                StructuralAccess::Owned | terminal_psi::reading_borrow_pair_pattern!()
            ) {
                return Err(malformed());
            }
            if parameter.access == StructuralAccess::Owned
                || !matches!(
                    self.structural_declaration(parameter.structural_type)?
                        .shape,
                    StructuralTypeShape::PrimitiveScalar(_)
                )
            {
                resolved
                    .storage_inputs
                    .capture_fields(
                        self,
                        boundary,
                        argument,
                        &resolved.values[argument_index],
                        resolved
                            .element_views
                            .get(argument_index)
                            .and_then(Option::as_ref),
                        resolved
                            .aggregate_backings
                            .get(argument_index)
                            .and_then(Option::as_ref),
                        argument_index,
                    )
                    .map_err(|error| error.in_argument_preparation("capture host storage cells"))?;
            }
        }
        if resolved.byte_sequences.is_empty() {
            resolved.bytes.resize(parameters.len(), None);
        }
        for (argument_index, binding) in resolved.byte_sequences.iter().enumerate() {
            if resolved.storage_inputs.buffers.iter().any(|buffer| matches!(buffer,
            crate::TerminalBoundaryStorageBuffer::ByteView(buffer) if buffer.argument_index() == argument_index)) {
            resolved.bytes.push(None);
            continue;
        }
            match binding {
                None => resolved.bytes.push(None),
                Some(ByteSequenceBinding::Immutable(view)) => {
                    resolved.bytes.push(Some(view.bytes().to_vec()));
                }
                Some(binding @ ByteSequenceBinding::Representation(view))
                    if view.access() != StructuralAccess::MutableBorrow =>
                {
                    resolved
                        .bytes
                        .push(Some(binding.snapshot(self)?.bytes().to_vec()));
                }
                Some(
                    binding @ (ByteSequenceBinding::Representation(_)
                    | ByteSequenceBinding::MutableArray { .. }
                    | ByteSequenceBinding::MutableField { .. }
                    | ByteSequenceBinding::MutableOwner { .. }),
                ) => {
                    let parameter = &parameters[argument_index];
                    let declaration = self.structural_declaration(parameter.structural_type)?;
                    let scope = match declaration.shape {
                        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                            ..
                        }) => BoundaryByteWriteScope::View,
                        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                            ..
                        }) => BoundaryByteWriteScope::Owner,
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => return Err(malformed()),
                    };
                    let (binding, buffer) =
                        BoundaryByteBufferBinding::capture(self, argument_index, binding, scope)?;
                    resolved.bytes.push(Some(buffer.bytes().to_vec()));
                    resolved.buffers.push(buffer);
                    resolved.bindings.push(binding);
                }
            }
        }
        Ok(resolved)
    }

    pub(crate) fn prepare_boundary_arguments(
        &self,
        parameters: &[StructuralParameterDeclaration],
        arguments: &[StructuralArgument],
    ) -> Result<BoundaryArguments, TerminalInterpretError> {
        if parameters.len() != arguments.len() {
            return Err(malformed());
        }
        #[inline]
        fn push_sparse<T>(
            slots: &mut Vec<Option<T>>,
            index: usize,
            value: Option<T>,
            capacity: usize,
        ) {
            if let Some(value) = value {
                if slots.is_empty() {
                    slots.reserve(capacity);
                }
                slots.resize_with(index, || None);
                slots.push(Some(value));
            } else if !slots.is_empty() {
                slots.push(None);
            }
        }
        let arg_count = arguments.len();
        let mut resolved = BoundaryArguments {
            local_identity_cursor: self.local_structural_identities.cursor(),
            values: Vec::with_capacity(arg_count),
            aggregate_backings: Vec::new(),
            bytes: Vec::new(),
            buffers: Vec::new(),
            storage_inputs: BoundaryStorageInputs::default(),
            bindings: Vec::new(),
            byte_sequences: Vec::new(),
            primitive_loans: Vec::new(),
            element_views: Vec::new(),
        };
        let mut local_array_roots: Option<
            crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
        > = None;
        for (arg_index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
            self.require_owned_value_claims(argument)?;
            let declaration = self.structural_declaration(parameter.structural_type)?;
            match &declaration.shape {
                StructuralTypeShape::PrimitiveScalar(_)
                    if parameter.access != StructuralAccess::Owned =>
                {
                    let loan = self.capture_primitive_loan(
                        parameter,
                        argument,
                        &mut resolved.local_identity_cursor,
                    )?;
                    resolved.values.push(loan.referent.clone());
                    push_sparse(&mut resolved.aggregate_backings, arg_index, None, arg_count);
                    push_sparse(
                        &mut resolved.primitive_loans,
                        arg_index,
                        Some(loan),
                        arg_count,
                    );
                    push_sparse(&mut resolved.byte_sequences, arg_index, None, arg_count);
                    push_sparse(&mut resolved.element_views, arg_index, None, arg_count);
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter
                | StructuralTypeShape::PrimitiveScalar(_) => {
                    push_sparse(&mut resolved.primitive_loans, arg_index, None, arg_count);
                    let (value, backing) = self
                        .present_structural_argument(argument, parameter.structural_type)
                        .map_err(|error| error.in_argument_preparation("resolve source storage"))?;
                    push_sparse(
                        &mut resolved.aggregate_backings,
                        arg_index,
                        backing,
                        arg_count,
                    );
                    push_sparse(&mut resolved.byte_sequences, arg_index, None, arg_count);
                    push_sparse(&mut resolved.element_views, arg_index, None, arg_count);
                    resolved.values.push(value);
                }
                StructuralTypeShape::FixedArray { .. } => {
                    push_sparse(&mut resolved.primitive_loans, arg_index, None, arg_count);
                    let roots = local_array_roots.get_or_insert_with(|| {
                        crate::storage::runtime_rows::DensePlaceRows::new_local(
                            self.local_account.as_ref(),
                        )
                    });
                    if let Some((referent, loan)) = self
                        .prepare_scalar_array_loan(
                            parameter,
                            argument,
                            &mut resolved.local_identity_cursor,
                            roots,
                        )
                        .map_err(|error| {
                            error.in_argument_preparation("prepare array backing loan")
                        })?
                    {
                        resolved.values.push(referent);
                        push_sparse(&mut resolved.aggregate_backings, arg_index, None, arg_count);
                        push_sparse(&mut resolved.byte_sequences, arg_index, None, arg_count);
                        push_sparse(
                            &mut resolved.element_views,
                            arg_index,
                            Some(loan),
                            arg_count,
                        );
                        continue;
                    }
                    let (value, backing) = self
                        .present_structural_argument(argument, parameter.structural_type)
                        .map_err(|error| error.in_argument_preparation("resolve source storage"))?;
                    push_sparse(
                        &mut resolved.aggregate_backings,
                        arg_index,
                        backing,
                        arg_count,
                    );
                    push_sparse(&mut resolved.byte_sequences, arg_index, None, arg_count);
                    push_sparse(&mut resolved.element_views, arg_index, None, arg_count);
                    resolved.values.push(value);
                }
                StructuralTypeShape::ElementView { .. } => {
                    push_sparse(&mut resolved.primitive_loans, arg_index, None, arg_count);
                    let roots = local_array_roots.get_or_insert_with(|| {
                        crate::storage::runtime_rows::DensePlaceRows::new_local(
                            self.local_account.as_ref(),
                        )
                    });
                    if let Some((referent, loan)) = self
                        .prepare_scalar_array_loan(
                            parameter,
                            argument,
                            &mut resolved.local_identity_cursor,
                            roots,
                        )
                        .map_err(|error| {
                            error.in_argument_preparation("prepare array backing loan")
                        })?
                    {
                        resolved.values.push(referent);
                        push_sparse(&mut resolved.aggregate_backings, arg_index, None, arg_count);
                        push_sparse(&mut resolved.byte_sequences, arg_index, None, arg_count);
                        push_sparse(
                            &mut resolved.element_views,
                            arg_index,
                            Some(loan),
                            arg_count,
                        );
                        continue;
                    }
                    let (value, backing) = self
                        .present_structural_argument(argument, parameter.structural_type)
                        .map_err(|error| error.in_argument_preparation("resolve source storage"))?;
                    push_sparse(
                        &mut resolved.aggregate_backings,
                        arg_index,
                        backing,
                        arg_count,
                    );
                    push_sparse(&mut resolved.byte_sequences, arg_index, None, arg_count);
                    let element_view = self
                        .bind_element_view_argument(parameter, argument, &value)
                        .map_err(|error| {
                            error.in_argument_preparation("bind element descriptor")
                        })?;
                    push_sparse(
                        &mut resolved.element_views,
                        arg_index,
                        element_view,
                        arg_count,
                    );
                    resolved.values.push(value);
                }
                StructuralTypeShape::ByteSequence(_) => {
                    push_sparse(&mut resolved.primitive_loans, arg_index, None, arg_count);
                    let roots = local_array_roots.get_or_insert_with(|| {
                        crate::storage::runtime_rows::DensePlaceRows::new_local(
                            self.local_account.as_ref(),
                        )
                    });
                    if let Some((referent, binding)) = self
                        .prepare_byte_sequence_loan(
                            parameter,
                            argument,
                            &mut resolved.local_identity_cursor,
                            roots,
                        )
                        .map_err(|error| {
                            error.in_argument_preparation("prepare byte backing loan")
                        })?
                    {
                        resolved.values.push(referent);
                        push_sparse(&mut resolved.aggregate_backings, arg_index, None, arg_count);
                        push_sparse(
                            &mut resolved.byte_sequences,
                            arg_index,
                            Some(binding),
                            arg_count,
                        );
                        push_sparse(&mut resolved.element_views, arg_index, None, arg_count);
                        continue;
                    }
                    let (value, backing) = self
                        .present_structural_argument(argument, parameter.structural_type)
                        .map_err(|error| error.in_argument_preparation("resolve source storage"))?;
                    push_sparse(
                        &mut resolved.aggregate_backings,
                        arg_index,
                        backing,
                        arg_count,
                    );
                    let binding = self
                        .bind_byte_sequence_argument(parameter, argument, &value, None)
                        .map_err(|error| error.in_argument_preparation("bind byte descriptor"))?;
                    push_sparse(&mut resolved.byte_sequences, arg_index, binding, arg_count);
                    push_sparse(&mut resolved.element_views, arg_index, None, arg_count);
                    resolved.values.push(value);
                }
                StructuralTypeShape::Reference { .. } => {
                    push_sparse(&mut resolved.primitive_loans, arg_index, None, arg_count);
                    let roots = local_array_roots.get_or_insert_with(|| {
                        crate::storage::runtime_rows::DensePlaceRows::new_local(
                            self.local_account.as_ref(),
                        )
                    });
                    if let Some((referent, binding)) = self
                        .prepare_byte_sequence_loan(
                            parameter,
                            argument,
                            &mut resolved.local_identity_cursor,
                            roots,
                        )
                        .map_err(|error| {
                            error.in_argument_preparation("prepare byte backing loan")
                        })?
                    {
                        resolved.values.push(referent);
                        push_sparse(&mut resolved.aggregate_backings, arg_index, None, arg_count);
                        push_sparse(
                            &mut resolved.byte_sequences,
                            arg_index,
                            Some(binding),
                            arg_count,
                        );
                        push_sparse(&mut resolved.element_views, arg_index, None, arg_count);
                        continue;
                    }
                    let (value, backing) = self
                        .present_structural_argument(argument, parameter.structural_type)
                        .map_err(|error| error.in_argument_preparation("resolve source storage"))?;
                    push_sparse(
                        &mut resolved.aggregate_backings,
                        arg_index,
                        backing,
                        arg_count,
                    );
                    push_sparse(&mut resolved.byte_sequences, arg_index, None, arg_count);
                    push_sparse(&mut resolved.element_views, arg_index, None, arg_count);
                    resolved.values.push(value);
                }
            }
        }
        Ok(resolved)
    }

    pub(crate) fn prepare_byte_sequence_loan(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        identity_cursor: &mut Option<u64>,
        local_array_roots: &mut crate::storage::runtime_rows::DensePlaceRows<
            TerminalStructuralValue,
        >,
    ) -> Result<Option<(TerminalStructuralValue, ByteSequenceBinding)>, TerminalInterpretError>
    {
        let types = self.structural_types();
        if terminal_semantics::borrowed_storage_parameter(parameter, types)
            && types.get(&parameter.structural_type).is_some_and(|row| {
                terminal_semantics::stored_reference_access(&row.shape).is_some()
            })
            && terminal_semantics::borrowed_storage_reference_ceiling(parameter, types).is_none()
        {
            return Ok(None);
        }
        if let Some(prepared) = self
            .prepare_byte_descriptor_argument(parameter, argument)
            .map_err(|error| error.in_argument_preparation("prepare resident byte descriptor"))?
        {
            return Ok(Some(prepared));
        }
        if let Some(prepared) = self
            .prepare_owner_view_argument(parameter, argument)
            .map_err(|error| error.in_argument_preparation("prepare byte owner view"))?
        {
            return Ok(Some(prepared));
        }
        if let Some(prepared) = self
            .prepare_array_view_argument_staged(
                parameter,
                argument,
                identity_cursor,
                local_array_roots,
            )
            .map_err(|error| error.in_argument_preparation("prepare byte array view"))?
        {
            return Ok(Some(prepared));
        }
        let declaration = self.structural_declaration(parameter.structural_type)?;
        if declaration.shape.is_bounded_owned_byte_sequence()
            && matches!(
                parameter.access,
                terminal_psi::exclusive_borrow_pair_pattern!()
            )
        {
            if argument.access != parameter.access
                || parameter.multiplicity != StructuralMultiplicity::Unrestricted
                || !parameter.projected_qualifications.is_empty()
            {
                return Err(malformed());
            }
            let binding = self.resolve_mutable_boundary_binding(parameter, argument)?;
            let referent = binding.owner_loan_referent().ok_or(malformed())?.clone();
            return Ok(Some((referent, binding)));
        }
        if parameter.access == StructuralAccess::SharedBorrow
            && declaration.shape.is_bounded_owned_byte_sequence()
        {
            if argument.access != StructuralAccess::SharedBorrow
                || parameter.multiplicity != StructuralMultiplicity::Unrestricted
                || !parameter.projected_qualifications.is_empty()
            {
                return Err(malformed());
            }
            return self
                .resolve_shared_owner_binding(parameter, argument)
                .map(Some);
        }
        if parameter.access == StructuralAccess::SharedBorrow
            && declaration.shape.is_borrowed_byte_view()
            && !argument.path.is_empty()
        {
            if argument.access != StructuralAccess::SharedBorrow
                || parameter.multiplicity != StructuralMultiplicity::Unrestricted
                || !parameter.projected_qualifications.is_empty()
            {
                return Err(malformed());
            }
            let (referent, binding) = self
                .resolve_shared_boundary_binding(parameter, argument)
                .map_err(|error| error.in_argument_preparation("prepare shared byte field"))?;
            if !self.byte_binding_qualifications_hold(
                &binding,
                parameter.structural_type,
                &parameter.qualifications,
            )? {
                return Err(malformed());
            }
            return Ok(Some((referent, binding)));
        }
        if parameter.access == StructuralAccess::MutableBorrow
            && declaration.shape.is_borrowed_byte_view()
        {
            if argument.access != StructuralAccess::MutableBorrow
                || parameter.multiplicity != StructuralMultiplicity::Unrestricted
                || !parameter.qualifications.is_empty()
                || !parameter.projected_qualifications.is_empty()
            {
                return Err(malformed());
            }
            let binding = self.resolve_mutable_boundary_binding(parameter, argument)?;
            let ByteSequenceBinding::MutableField {
                field: destination,
                capacity,
                referent,
                ..
            } = &binding
            else {
                return Err(malformed());
            };
            let bytes = self
                .structural_byte_sequence_fields
                .require(destination)?
                .immutable()?
                .bytes();
            if bytes.len() as u128 > u128::from(*capacity) {
                return Err(malformed());
            }
            return Ok(Some((referent.clone(), binding)));
        }
        Ok(None)
    }

    fn prepare_owner_view_argument(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
    ) -> Result<Option<(TerminalStructuralValue, ByteSequenceBinding)>, TerminalInterpretError>
    {
        let types = self.structural_types();
        if parameter.access != StructuralAccess::SharedBorrow
            || !argument.path.is_empty()
            || !types
                .get(&parameter.structural_type)
                .is_some_and(|declaration| declaration.shape.is_borrowed_byte_view())
        {
            return Ok(None);
        }
        let Some(owner) = self.structural_values.get(&argument.place) else {
            return Ok(None);
        };
        if !types
            .get(&owner.structural_type)
            .is_some_and(|declaration| declaration.is_bounded_owned_byte_sequence())
        {
            return Ok(None);
        }
        if argument.access != StructuralAccess::SharedBorrow
            || parameter.multiplicity != StructuralMultiplicity::Unrestricted
            || !parameter.projected_qualifications.is_empty()
            || crate::engine::custody::place_is_claimed(&self.live_claims, argument.place)
        {
            return Err(malformed());
        }
        let (_, bytes) = self.bounded_owner_snapshot(argument)?;
        if !terminal_semantics::byte_literal_qualifications_hold_in(
            self.program.catalogs.types.structural_domains.iter(),
            parameter.structural_type,
            &parameter.qualifications,
            bytes.bytes(),
        ) {
            return Err(malformed());
        }
        let mut view = owner.clone();
        view.structural_type = parameter.structural_type;
        view.qualifications = parameter.qualifications.to_vec();
        let bytes = bytes.with_descriptor_home(view.clone());
        Ok(Some((view, ByteSequenceBinding::Immutable(bytes))))
    }

    fn resolve_mutable_boundary_binding(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
    ) -> Result<ByteSequenceBinding, TerminalInterpretError> {
        if let Some(value) = self.declared_byte_owner(argument)? {
            if value.structural_type != parameter.structural_type {
                return Err(malformed());
            }
            return self.lend_declared_owner(parameter, &value);
        }
        let (mut parent, identity, field, namespace) =
            self.structural_field_binding_frame(argument)?;
        let Some(ByteSequenceCarrier::BoundedOwned { capacity }) =
            field.field_type.byte_sequence_carrier()
        else {
            return Err(malformed());
        };
        let destination = StructuralByteSequenceRuntimeField {
            parent: StructuralRuntimePlace::from(&parent),
            namespace,
            field: field.id,
        };

        let parent_type = parent.structural_type;
        parent.structural_type = parameter.structural_type;
        parent.qualifications = parameter.qualifications.to_vec();
        parent.projected_qualifications = parameter.projected_qualifications.to_vec();
        parent.path.push(StructuralPathSegment::Field(identity));

        let binding = ByteSequenceBinding::MutableField {
            field: destination,
            capacity,
            parent_type,
            referent: parent,
            descriptor_home: None,
        };
        binding
            .validate_mutable_referent(self, binding.owner_loan_referent().ok_or(malformed())?)?;
        Ok(binding)
    }

    fn lend_declared_owner(
        &self,
        parameter: &StructuralParameterDeclaration,
        owner: &TerminalStructuralValue,
    ) -> Result<ByteSequenceBinding, TerminalInterpretError> {
        if !self
            .structural_declaration(owner.structural_type)?
            .shape
            .is_bounded_owned_byte_sequence()
            || owner.qualifications != parameter.qualifications
        {
            return Err(malformed());
        }
        if let Some(binding) = self.captured_byte_owner_binding(owner) {
            binding.validate_mutable_referent(self, owner)?;
            return Ok(binding.clone());
        }
        self.lend_original_byte_owner(owner)
    }

    pub(crate) fn lend_original_byte_owner(
        &self,
        owner: &TerminalStructuralValue,
    ) -> Result<ByteSequenceBinding, TerminalInterpretError> {
        let coordinate = StructuralRuntimePlace::from(owner);
        let Some(ByteSequenceCarrier::BoundedOwned { capacity }) = self
            .structural_types()
            .get(&owner.structural_type)
            .and_then(|declaration| match &declaration.shape {
                StructuralTypeShape::ByteSequence(carrier) => Some(*carrier),
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => None,
            })
        else {
            return Err(malformed());
        };
        let home = if self.structural_byte_storage.contains_key(&coordinate) {
            crate::storage::byte_sequences::binding::ByteOwnerHome::Storage(coordinate)
        } else {
            let frames = std::iter::once((
                self.call_stack.current(),
                self.current_machine,
                &self.structural_values,
                &self.byte_sequence_values,
            ))
            .chain(self.call_stack.stored().map(|(depth, frame)| {
                (
                    depth,
                    frame.current_machine,
                    &frame.structural_values,
                    &frame.byte_sequence_values,
                )
            }));
            let mut selected_home = None;
            for (depth, machine, values, bindings) in frames {
                for (place, value) in values {
                    if StructuralRuntimePlace::from(value) != coordinate
                        || value.structural_type != owner.structural_type
                    {
                        continue;
                    }
                    let Some(binding) = bindings.get(place) else {
                        continue;
                    };
                    match binding {
                        ByteSequenceBinding::MutableOwner { .. }
                        | ByteSequenceBinding::MutableField { .. } => {
                            binding.validate_mutable_referent(self, owner)?;
                            return Ok(binding.clone());
                        }
                        ByteSequenceBinding::Immutable(_) if value.path.is_empty() => {
                            let (declaration, body) =
                                self.program.verified_machine_with_body(machine)?;
                            let owns_storage = body
                                .structural_parameter(declaration, *place)
                                .is_some_and(|parameter| {
                                    parameter.access == StructuralAccess::Owned
                                        && parameter.structural_type == owner.structural_type
                                })
                                || declaration
                                    .structural_place(*place)
                                    .and_then(|place| place.kind.as_operation_result())
                                    .is_some_and(|(_, structural_type)| {
                                        structural_type == owner.structural_type
                                    });
                            if owns_storage {
                                selected_home = Some(
                                    crate::storage::byte_sequences::binding::ByteOwnerHome::Frame {
                                        depth,
                                        machine,
                                        place: *place,
                                    },
                                );
                                break;
                            }
                        }
                        ByteSequenceBinding::Immutable(_)
                        | ByteSequenceBinding::Representation(_)
                        | ByteSequenceBinding::MutableArray { .. } => {}
                    }
                }
                if selected_home.is_some() {
                    break;
                }
            }
            selected_home.ok_or(malformed())?
        };
        let binding = ByteSequenceBinding::MutableOwner {
            home,
            capacity,
            referent: owner.clone(),
            descriptor_home: None,
        };
        binding.validate_mutable_referent(self, owner)?;
        Ok(binding)
    }

    fn resolve_shared_owner_binding(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
    ) -> Result<(TerminalStructuralValue, ByteSequenceBinding), TerminalInterpretError> {
        let Some(value) = self.declared_byte_owner(argument)? else {
            return self.resolve_shared_boundary_binding(parameter, argument);
        };
        if value.structural_type != parameter.structural_type
            || parameter
                .qualifications
                .iter()
                .any(|domain| !value.qualifications.contains(domain))
        {
            return Err(malformed());
        }
        let (_, bytes) = self.bounded_owner_snapshot(argument)?;
        Ok((
            value.clone(),
            ByteSequenceBinding::Immutable(bytes.with_descriptor_home(value)),
        ))
    }

    pub(crate) fn bounded_owner_snapshot(
        &self,
        argument: &StructuralArgument,
    ) -> Result<(StructuralRuntimePlace, ByteSequenceView), TerminalInterpretError> {
        if argument.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let (coordinate, bytes, capacity) =
            if let Some(value) = self.declared_byte_owner(argument)? {
                let Some(StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                    capacity,
                })) = self
                    .structural_types()
                    .get(&value.structural_type)
                    .map(|row| &row.shape)
                else {
                    return Err(malformed());
                };
                let binding = self.byte_descriptor_binding(argument, &value)?;
                let ByteSequenceBinding::Immutable(bytes) = self.reborrow_byte_sequence_binding(
                    &binding,
                    &value,
                    StructuralAccess::SharedBorrow,
                )?
                else {
                    return Err(malformed());
                };
                (StructuralRuntimePlace::from(&value), bytes, *capacity)
            } else {
                let (mut parent, identity, field, namespace) =
                    self.structural_field_binding_frame(argument)?;
                let Some(ByteSequenceCarrier::BoundedOwned { capacity }) =
                    field.field_type.byte_sequence_carrier()
                else {
                    return Err(malformed());
                };
                let bytes = self
                    .structural_byte_sequence_fields
                    .get(&StructuralByteSequenceRuntimeField {
                        parent: StructuralRuntimePlace::from(&parent),
                        namespace,
                        field: field.id,
                    })
                    .ok_or(malformed())?
                    .immutable()?
                    .clone();
                parent.path.push(StructuralPathSegment::Field(identity));
                (StructuralRuntimePlace::from(&parent), bytes, capacity)
            };
        if bytes.len() as u128 > u128::from(capacity) {
            return Err(malformed());
        }
        Ok((coordinate, bytes))
    }

    fn resolve_shared_boundary_binding(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
    ) -> Result<(TerminalStructuralValue, ByteSequenceBinding), TerminalInterpretError> {
        let (mut parent, identity, field, namespace) =
            self.structural_field_binding_frame(argument)?;
        let carrier = field
            .field_type
            .byte_sequence_carrier()
            .ok_or(malformed())?;
        if !carrier.is_owned_or_shared_byte_carrier() {
            return Err(malformed());
        }
        let source = StructuralByteSequenceRuntimeField {
            parent: StructuralRuntimePlace::from(&parent),
            namespace,
            field: field.id,
        };
        let bytes = self
            .structural_byte_sequence_fields
            .require(&source)?
            .immutable()?;
        let bytes = match carrier {
            ByteSequenceCarrier::BorrowedView { .. } => bytes.clone(),
            ByteSequenceCarrier::BoundedOwned { .. } => ByteSequenceView::new(
                ByteSequenceStorage::copy(bytes.bytes(), self.account.as_ref())?,
            ),
            ByteSequenceCarrier::BoundedView { .. } => {
                return Err(malformed());
            }
        };
        parent.structural_type = parameter.structural_type;
        parent.qualifications = parameter.qualifications.to_vec();
        parent.projected_qualifications = parameter.projected_qualifications.to_vec();
        parent.path.push(StructuralPathSegment::Field(identity));
        let bytes = bytes.with_descriptor_home(parent.clone());
        Ok((parent, ByteSequenceBinding::Immutable(bytes)))
    }

    fn structural_field_binding_frame<'a>(
        &'a self,
        argument: &'a StructuralArgument,
    ) -> Result<
        (
            TerminalStructuralValue,
            terminal_psi::TerminalIdentityIndex,
            &'a terminal_psi::StructuralFieldDeclaration,
            crate::boundary::values::StructuralFieldNamespace,
        ),
        TerminalInterpretError,
    > {
        let Some((StructuralPathSegment::Field(identity), prefix)) = argument.path.split_last()
        else {
            return Err(malformed());
        };
        let (prefix, case) = match prefix.split_last() {
            Some((StructuralPathSegment::Case(case), prefix)) => (prefix, Some(*case)),
            _ => (prefix, None),
        };
        let parent = self.resolve_live_projection(argument.place, prefix, argument.access)?;
        let (fields, namespace) = self.active_field_declarations(
            parent.structural_type,
            &StructuralRuntimePlace::from(&parent),
            case,
        )?;
        let field = terminal_psi::live_field_by_identity(fields, *identity).ok_or(malformed())?;
        Ok((parent, *identity, field, namespace))
    }
}
