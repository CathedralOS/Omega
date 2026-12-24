// We marshal, validate, and lend structural arguments across a component call
// boundary between two separate `TerminalProgram`s. Because receiver and
// provider have distinct type IDs and identity tables,
// `prepare_component_arguments` checks matching access, multiplicity, linear
// claims, and nominal identities, remaps domain memberships through
// `AdmittedComponentProvider`, captures owned values via `component_contents`,
// lends borrowed byte/scalar/empty/opaque carriers under a shared
// `ScalarLoanScope`, and rejects overlapping exclusive byte windows. Once the
// child frame starts, `ComponentInputCustody::establish_lent_inputs` installs
// those lent views into the child execution.

// Call invocation, yielding, and result reception live in `component_calls`
// and `component_references`; this module only stages, validates, and
// establishes component inputs.

use crate::SortedIdSet;
use crate::engine::custody::validate_boundary_requirements;

use semantic_vocabulary::{BlockId, ClaimId, MachineId, PlaceId};
use terminal_psi::{
    BoundaryMachineDeclaration, CompletionReceipt, StructuralAccess, StructuralAffineDiscard,
    StructuralArgument, StructuralMultiplicity,
};

use super::component_empty_arguments::{SharedEmptyArgument, empty_record};
use super::component_scalar_arguments::LentScalarArgument;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::embedding::program::TerminalProgram;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::{ByteSequenceView, binding::ByteSequenceBinding};

pub(crate) struct PreparedComponentArguments {
    pub(crate) custody: ComponentInputCustody,
    pub(crate) remaining_affine: SortedIdSet<StructuralAffineDiscard>, // Caller's affine frontier after consuming owned component inputs.
    pub(crate) remaining_claims: crate::SortedIdMap<ClaimId, crate::engine::execution::LiveClaim>, // Caller's claims after applying `completion_receipts`.
    pub(crate) retired_sources: Vec<PlaceId>, // Owned caller places removed once `binding.prepare` succeeds.
    pub(crate) borrowed_mutations: Vec<StructuralRuntimePlace>, // Caller homes whose stored provenance must be invalidated for mutable lends.
}

pub(crate) struct ComponentInputCustody {
    pub(crate) source: Option<crate::boundary::effects::byte_buffers::BoundaryArguments>, // Retained while any input is lent so caller storage stays pinned.
    pub(crate) values: Vec<TerminalStructuralValue>,
    pub(crate) contents: Vec<crate::TerminalStructuralContents>,
    byte_arguments: Vec<(usize, ComponentByteInput)>,
    opaque_arguments: Vec<usize>,
    scalar_arguments: Vec<LentScalarArgument>,
    empty_arguments: Vec<SharedEmptyArgument>,
    _scalar_scope: Option<crate::storage::scalar_storage::ScalarLoanScope>, // Dropped when the call finishes to release lent scalar/byte locks.
}

enum ComponentByteInput {
    Shared(ByteSequenceView),
    Mutable(crate::component_byte_loans::ComponentByteArray),
}

impl ComponentByteInput {
    fn range(
        &self,
    ) -> Result<
        Option<crate::storage::storage_addresses::ByteAddressRange<'_>>,
        TerminalInterpretError,
    > {
        let (first, offset, length) = match self {
            Self::Shared(view) => {
                let Some((first, offset)) = view.component_array_address(0) else {
                    return Ok(None);
                };
                (first, offset, view.len())
            }
            Self::Mutable(array) => {
                let Some(first) = &array.first else {
                    return Ok(None);
                };
                (first, 0, array.cells.cells().len())
            }
        };
        first.byte_range(offset, length).map(Some)
    }
}

impl ComponentInputCustody {
    pub(crate) fn establish_lent_inputs(
        &self,
        child: &mut TerminalExecution<'_>,
    ) -> Result<(), TerminalInterpretError> {
        if self.source.is_none() && self.byte_arguments.is_empty() {
            return Ok(());
        }
        let program = child.program.clone();
        let entry = program.verified_machine(child.current_machine)?;
        if entry.structural_parameters.len() != self.values.len() {
            return Err(malformed());
        }
        for &(index, ref view) in &self.byte_arguments {
            let parameter = entry.structural_parameters.get(index).ok_or(malformed())?;
            let home = child.structural_value(parameter.place)?.clone();
            let binding = match view {
                ComponentByteInput::Shared(bytes) => {
                    ByteSequenceBinding::Immutable(bytes.clone().with_descriptor_home(home))
                }
                ComponentByteInput::Mutable(lender) => lender.bind(child, home)?,
            };
            if child
                .byte_sequence_values
                .insert(parameter.place, binding)?
                .is_some()
            {
                return Err(malformed());
            }
        }
        for &index in &self.opaque_arguments {
            let parameter = entry.structural_parameters.get(index).ok_or(malformed())?;
            let value = self.values.get(index).ok_or(malformed())?;
            if !matches!(
                parameter.access,
                terminal_psi::reading_borrow_pair_pattern!()
            ) {
                return Err(malformed());
            }
            let home = StructuralRuntimePlace::from(child.structural_value(parameter.place)?);
            child.component_lent_host_atoms.insert(home.clone(), ())?;
            child.structural_host_atoms.insert(
                home,
                crate::storage::structural_storage::HostStructuralPayload::Opaque(
                    value.opaque_identity,
                ),
            )?;
        }
        for argument in &self.empty_arguments {
            argument.establish(child)?;
        }
        for argument in &self.scalar_arguments {
            argument.establish(child)?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct ComponentCallScope {
    pub(crate) float_evaluation: crate::float_result_policy::FloatEvaluation,
    pub(crate) namespace: Option<u64>,
    machine: MachineId, // Exact caller frame identity checked on every resume of a yielded component call.
    block: BlockId,
    depth: usize,
}

impl<'artifact> TerminalExecution<'artifact> {
    pub(crate) fn component_borrows_scalar_cells(
        &self,
        value: &crate::boundary::values::TerminalStructuralValue,
    ) -> Result<bool, TerminalInterpretError> {
        use crate::storage::structural_storage::cells;
        let home = StructuralRuntimePlace::from(value);
        Ok(cells(&self.structural_primitive_storage, &home)
            .next()
            .is_some()
            || cells(&self.structural_scalar_fields, &home)
                .next()
                .is_some()
            || (self.array_initialization.has_zeroed_elements(&home)
                && !empty_record(self, value)?))
    }

    pub(crate) fn component_call_scope(&self) -> ComponentCallScope {
        ComponentCallScope {
            float_evaluation: self.float_evaluation,
            namespace: self.local_structural_identities.exposure_namespace,
            machine: self.current_machine,
            block: self.current,
            depth: self.call_stack.current(),
        }
    }

    pub(crate) fn prepare_component_arguments(
        &mut self,
        arguments: &[StructuralArgument],
        completion_receipts: &[CompletionReceipt],
        receiver: &BoundaryMachineDeclaration,
        provider: &TerminalProgram<'artifact>,
        selected: &psi_provider_selections::AdmittedComponentProvider,
    ) -> Result<PreparedComponentArguments, TerminalInterpretError> {
        let reject = |reason| TerminalInterpretError::UnsupportedSemanticVariant(reason);
        let supplied = provider
            .program
            .verified_boundary_machine(&selected.provider_boundary())?;
        let entry = provider.program.verified_machine(selected.candidate())?;
        if receiver.structural_parameters.len() != supplied.structural_parameters.len()
            || arguments.len() != receiver.structural_parameters.len()
            || entry.structural_parameters.len() != arguments.len()
            || !entry.content_entry_claims.is_empty()
            || entry.entry_claims.len()
                != supplied
                    .structural_parameters
                    .iter()
                    .filter(|parameter| parameter.multiplicity == StructuralMultiplicity::Linear)
                    .count()
        {
            return Err(malformed());
        }
        let mut prepared =
            self.prepare_boundary_arguments(&receiver.structural_parameters, arguments)?;
        crate::engine::custody::bind_active_structural_arguments(
            &receiver.structural_parameters,
            &prepared.values,
            &self.structural_types(),
            &self.array_initialization.cases(&self.structural_cases),
            self.account.as_ref(),
        )?;
        validate_boundary_requirements(receiver, |index| prepared.values.get(index))?;
        let byte_arguments =
            prepared.take_component_byte_views(self.local_structural_identities.cursor())?;
        let lending = arguments
            .iter()
            .any(|argument| argument.access != StructuralAccess::Owned);
        let mut values = if lending {
            prepared.values.clone()
        } else {
            std::mem::take(&mut prepared.values)
        };
        let mut contents = Vec::new();
        let mut opaque_arguments = Vec::new();
        let mut scalar_arguments = Vec::new();
        let mut empty_arguments = Vec::new();
        let mut remaining_affine = self.live_affine_frontier.clone();
        let receiver_types = self.structural_types();
        let provider_types = provider.program.structural_types();
        for (argument_index, (((argument, required), supplied), value)) in arguments
            .iter()
            .zip(&receiver.structural_parameters)
            .zip(&supplied.structural_parameters)
            .zip(&mut values)
            .enumerate()
        {
            let linear = required.multiplicity == StructuralMultiplicity::Linear;
            let receiver_type = receiver_types
                .get(&required.structural_type)
                .ok_or(malformed())?;
            let provider_type = provider_types
                .get(&supplied.structural_type)
                .ok_or(malformed())?;
            let owned = argument.access == StructuralAccess::Owned;
            let lent = matches!(
                argument.access,
                terminal_psi::reading_borrow_pair_pattern!()
            );
            let error = |detail: String| TerminalInterpretError::StructuralArgumentPreparation {
                stage: "component input",
                detail: format!("argument {argument_index}: {detail}").into(),
            };
            if argument.access != required.access
                || required.access != supplied.access
                || (!owned && !lent)
            {
                return Err(error(format!(
                    "caller access {:?}, receiving access {:?}, provider access {:?}",
                    argument.access, required.access, supplied.access
                )));
            }
            if required.multiplicity != supplied.multiplicity
                || receiver_type.owns_linear_claim != linear
                || provider_type.owns_linear_claim != linear
            {
                return Err(error(format!(
                    "multiplicity or linear custody differs: receiver {:?}, provider {:?}",
                    required.multiplicity, supplied.multiplicity
                )));
            }
            if !required.projected_qualifications.is_empty()
                || !supplied.projected_qualifications.is_empty()
                || !value.projected_qualifications.is_empty()
            {
                return Err(error(
                    "component input has unsupported projected qualifications".into(),
                ));
            }
            let byte_view = byte_arguments.contains_key(&argument_index);
            if let Some(binding) = byte_arguments.get(&argument_index) {
                let admits = |shape: &terminal_psi::StructuralTypeShape| match shape {
                    terminal_psi::StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { access },
                    ) => !access.is_some_and(|access| access != required.access),
                    terminal_psi::StructuralTypeShape::Opaque
                    | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                    | terminal_psi::StructuralTypeShape::Reference { .. }
                    | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
                    | terminal_psi::StructuralTypeShape::ElementView { .. }
                    | terminal_psi::StructuralTypeShape::Record { .. }
                    | terminal_psi::StructuralTypeShape::FixedArray { .. }
                    | terminal_psi::StructuralTypeShape::Sum { .. }
                    | terminal_psi::StructuralTypeShape::Mixed { .. }
                    | terminal_psi::StructuralTypeShape::TargetSum { .. }
                    | terminal_psi::StructuralTypeShape::AtomicCell(_)
                    | terminal_psi::StructuralTypeShape::TypeParameter => false,
                };
                if binding.access() != required.access
                    || !admits(&receiver_type.shape)
                    || !admits(&provider_type.shape)
                {
                    return Err(error(format!(
                        "byte loan has incompatible access or shape: receiving {:?} {:?}, provider {:?} {:?}",
                        required.access, receiver_type.shape, supplied.access, provider_type.shape
                    )));
                }
            }
            // A shared descriptor only lends its checked view and never
            // transfers ownership of the array. Owned and generic carriers
            // still need their ordinary no-code cleanup or linear claim.
            if !linear
                && !byte_view
                && (!receiver_type.no_code_affine_cleanup || !provider_type.no_code_affine_cleanup)
            {
                return Err(error(
                    "component transfer lacks checked no-code cleanup".into(),
                ));
            }
            let receiving_identity = self
                .program
                .catalogs
                .identities
                .text(receiver_type.identity);
            let supplying_identity = provider
                .program
                .catalogs
                .identities
                .text(provider_type.identity);
            // Provider admission matched the callable contract and result lifetimes.
            // Each artifact names the shared input region locally. The scoped
            // view above establishes the same byte element and access in both.
            if !byte_view
                && !receiving_identity
                    .zip(supplying_identity)
                    .is_some_and(|(left, right)| !left.is_empty() && left == right)
            {
                return Err(error(format!(
                    "closed structural types differ: receiver {receiving_identity:?}, provider {supplying_identity:?}"
                )));
            }
            if owned
                && crate::engine::custody::has_live_loan(self.reference_referents.as_map(), value)
            {
                return Err(error(
                    "an owned component input still has a live loan".into(),
                ));
            }
            if lent {
                self.validate_descriptor_borrow(argument, required.access)?;
            }
            let formal = &entry.structural_parameters[argument_index];
            if formal.structural_type != supplied.structural_type
                || formal.multiplicity != supplied.multiplicity
                || formal.access != supplied.access
            {
                return Err(reject(
                    "component entry differs from its admitted structural contract",
                ));
            }
            let mut entry_claims = entry
                .entry_claims
                .iter()
                .filter(|claim| claim.input == formal.place);
            let receipt_index = u32::try_from(argument_index).map_err(|_| malformed())?;
            let mut receipts = completion_receipts
                .iter()
                .filter(|receipt| receipt.argument_index == receipt_index);
            let carried_claim = if linear {
                let claim = entry_claims
                    .next()
                    .ok_or_else(|| reject("linear component input lacks its whole entry claim"))?;
                let receipt = receipts.next().ok_or_else(|| {
                    reject("linear component input lacks its actual caller claim")
                })?;
                let live = self
                    .live_claims
                    .get(&receipt.claim)
                    .ok_or_else(|| reject("linear component input claim is not live"))?;
                if !claim.path.is_empty()
                    || !receipt.path.is_empty()
                    || entry_claims.next().is_some()
                    || receipts.next().is_some()
                    || live.place != Some(argument.place)
                    || live.path != argument.path
                    || live.multiplicity != Some(StructuralMultiplicity::Linear)
                {
                    return Err(reject(
                        "linear component input lacks exactly one whole owned claim",
                    ));
                }
                Some(receipt.claim)
            } else if entry_claims.next().is_some() || receipts.next().is_some() {
                return Err(reject(
                    "nonlinear component input carries unexpected claims",
                ));
            } else {
                None
            };
            if self.live_claims.iter().any(|(identity, claim)| {
                claim.place == Some(argument.place)
                    && terminal_semantics::structural_paths_may_overlap(&claim.path, &argument.path)
                    && Some(*identity) != carried_claim
            }) {
                return Err(reject(
                    "component input overlaps another live ownership claim",
                ));
            }
            let home = StructuralRuntimePlace::from(&*value);
            let within_value = |stored: &StructuralRuntimePlace| {
                stored.opaque_identity == home.opaque_identity
                    && stored.path.starts_with(&home.path)
            };
            if lent
                && (self.structural_cases.keys().any(within_value)
                    || self.structural_byte_storage.keys().any(within_value)
                    || self.array_initialization.has_empty_array(&home))
            {
                return Err(reject(
                    "component borrowed input needs its original materialized storage carrier",
                ));
            }
            if self.reference_referents.keys().any(within_value)
                || self.structural_element_view_fields.keys().any(within_value)
                || self.original_storage_roots.keys().any(within_value)
                || self.provider_storage.descriptors.keys().any(within_value)
                || self
                    .provider_storage
                    .completed_profiles
                    .keys()
                    .any(within_value)
                || self
                    .activation_storage
                    .claim_descriptors
                    .keys()
                    .any(within_value)
                || self.structural_byte_descriptors.keys().any(within_value)
                || self
                    .structural_byte_sequence_fields
                    .keys()
                    .any(|field| within_value(&field.parent))
            {
                return Err(reject(
                    "component input requires a loan or resource storage transfer carrier",
                ));
            }
            if byte_view {
                // Its shared backing is installed alongside the child parameter.
            } else if lent && self.component_borrows_scalar_cells(value)? {
                scalar_arguments.push(self.prepare_component_scalar_argument(
                    value,
                    argument_index,
                    required.access,
                    provider,
                    supplied.structural_type,
                )?);
            } else if self.forward_host_atom(value).is_none() {
                if required.access == StructuralAccess::SharedBorrow
                    && let Some(original) =
                        self.prepare_shared_empty_argument(value, argument_index)?
                {
                    empty_arguments.push(original);
                } else if !owned {
                    return Err(reject(
                        "component input requires actual unchanged opaque host storage",
                    ));
                } else {
                    contents.push(self.capture_component_contents(
                        argument,
                        value,
                        argument_index,
                        provider,
                        supplied.structural_type,
                    )?);
                }
            } else if lent {
                opaque_arguments.push(argument_index);
            }
            for domain in &mut value.qualifications {
                *domain = selected
                    .input_membership(argument_index, *domain)
                    .ok_or_else(|| {
                        reject("component input membership has no admitted destination theory")
                    })?;
            }
            if value.qualifications.len() > 1 && !value.qualifications.is_sorted() {
                value.qualifications.sort_unstable();
            }
            value.structural_type = supplied.structural_type;
            if owned && required.multiplicity == StructuralMultiplicity::Affine {
                self.consume_affine_call_argument(&mut remaining_affine, argument)?;
            }
        }
        let retired_sources = super::frames::transferred_call_sources(
            arguments,
            &receiver.structural_parameters,
            &self.structural_values,
        )?;
        let remaining_claims = crate::engine::custody::complete_claims(
            &self.live_claims,
            arguments,
            completion_receipts,
        )?;
        let mut borrowed_mutations: Vec<_> = scalar_arguments
            .iter()
            .filter_map(|argument| argument.mutated_home().cloned())
            .collect();
        let scalar_scope = (!scalar_arguments.is_empty()
            || byte_arguments
                .values()
                .any(|binding| binding.access() == StructuralAccess::MutableBorrow))
        .then(crate::storage::scalar_storage::ScalarLoanScope::new);
        let mut scalar_views =
            crate::instructions::calls::component_scalar_arguments::LentScalarViewTable::default();
        let scalar_arguments = scalar_arguments
            .into_iter()
            .map(|argument| {
                argument.lend(
                    self,
                    scalar_scope.as_ref().ok_or(malformed())?,
                    &mut scalar_views,
                )
            })
            .collect::<Result<_, _>>()?;
        let byte_arguments = byte_arguments
            .into_iter()
            .map(|(index, binding)| {
                let input = match binding {
                    ByteSequenceBinding::Immutable(mut view) => {
                        view.lend_array_to_component(self)?;
                        ComponentByteInput::Shared(view)
                    }
                    ByteSequenceBinding::MutableArray {
                        array,
                        array_type,
                        offset,
                        length,
                        ..
                    } => {
                        borrowed_mutations.push(array.referent.clone());
                        let window = crate::storage::byte_sequences::OriginalByteArrayWindow {
                            array,
                            array_type,
                            offset: usize::try_from(offset).map_err(|_| malformed())?,
                            length: usize::try_from(length).map_err(|_| malformed())?,
                        };
                        ComponentByteInput::Mutable(self.lend_component_byte_array(
                            &window,
                            scalar_scope.as_ref().ok_or(malformed())?,
                        )?)
                    }
                    ByteSequenceBinding::Representation(_)
                    | ByteSequenceBinding::MutableField { .. }
                    | ByteSequenceBinding::MutableOwner { .. } => return Err(malformed()),
                };
                Ok((index, input))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut ranges = Vec::new();
        for (_, input) in &byte_arguments {
            if let Some(range) = input.range()? {
                let mutable = matches!(input, ComponentByteInput::Mutable(_));
                if ranges
                    .iter()
                    .any(|(prior, exclusive)| (mutable || *exclusive) && range.overlaps(prior))
                {
                    return Err(reject("component byte inputs overlap an exclusive window"));
                }
                ranges.push((range, mutable));
            }
        }
        Ok(PreparedComponentArguments {
            custody: ComponentInputCustody {
                source: lending.then_some(prepared),
                values,
                contents,
                byte_arguments,
                opaque_arguments,
                scalar_arguments,
                empty_arguments,
                _scalar_scope: scalar_scope,
            },
            remaining_affine,
            remaining_claims,
            retired_sources,
            borrowed_mutations,
        })
    }
}
